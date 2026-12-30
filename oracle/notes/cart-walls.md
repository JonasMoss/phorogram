# How much of a signed CART history do we need?

*Paper argument, research proposals and mesh diagnostics. The uniform expectation bound is open.*

The target is [middle-half CART with perfect pruning from one long root](cart-long.md). The [current computer-assisted draft](cart-propagation.md#8-one-long-root) gives a normalized lower bound of 2.101 in the long-root limit against the equal-bin benchmark 3. A different sufficient test is to clear **3.001 in every terminal contact state** with an eight-cut score. That would give [more than 3.0005 above length 96](cart-gate.md), subject to the reductions in those notes.

The [ordered-wall comparison](#winning-heights-between-ordered-walls) reduces uncertainty about the height of a continuous signed winner to a sequence of scalar bounds at each winning location. It includes contact at the endpoints. The [box calculation](#a-single-reference-law-for-a-box-of-locations) uses the one-sided version. A lower comparison wall for reachable histories could prevent overly cheap truncations of the height distribution.

There is a [limit to pointwise methods](#why-pointwise-prices-alone-cannot-reach-three). Under arbitrary earlier upper tests, even keeping two endpoint lines and using the exact winning density at each location cannot certify 3 by the recursion specified there.

The [surviving mass recursion](#carrying-the-surviving-mass-down-the-tree) links prices at successive nodes. Its [full-mass application](#a-full-mass-calculation) gives 3.322337 on a fresh matched block. The [parent density ratio](#how-much-can-the-child-law-change-at-a-given-parent-height) also controls distortion of both full child costs even when absolute entrance masses are unknown. The [joint price test](#allocating-the-initial-surplus-across-locations) combines both density orders with this quantitative control. An [exact deletion test](#exactly-when-an-endpoint-constraint-can-be-dropped) identifies cases where forgetting an old endpoint loses no mass.

A [single allowance for all descendants](#one-allowance-for-an-entire-selected-frontier) bounds the expected cost of forgetting earlier constraints at the same observed pins. It uses a change in the midpoint mean and includes the two new contacts at a continuous split. [Averaging this change](#averaging-the-change-at-both-midpoints) gives a transfer with coefficient 0.0635 above length 384.

The [two child laws](#charging-both-child-laws-to-the-same-cap) use a common allowance from the cumulative mass comparison. Changes to either law lower the allowed density of that winning cut.

The [Gaussian calculation](#squared-noise-at-a-winning-cut) compares selection with a fixed cut and identifies the extra boundary terms at a selected node. It uses the untruncated noise for both signs and a [capped payment](#a-capped-payment-on-the-signed-tree) for the signed tree. The [transfer inequality](#transferring-a-constraint-to-both-children) pays for selected child laws out of a linear functional on the parent.

## 1. Keep two endpoint constraints and one other constraint

A signed winner fixes a ceiling on the path over the search interval. At a descendant, several such ceilings may overlap. Keep the lower envelope of the ceilings, restricted to their actual domains. Whenever a retained function equals that envelope only where another one gives the same bound, the redundant function can be discarded. Remove redundant functions one at a time.

At the start there are at most [two walls touching the endpoints](cart-contact.md#1-state-and-score). After a signed cut, each new interval inherits a wall at the new endpoint and possibly one at its other endpoint. Among the remaining walls there can now be the constraint at the endpoint just lost and one previously retained extra constraint. Apply the following rule separately to each child.

* Keep the endpoint constraints. Omit all parts of the other constraints already implied by them.
* If a single other wall suffices everywhere else, keep it. If two are needed, credit **zero on this child**. Keep the parent payment and the other child. At a forced tip pay the known bias without any wall test.
* As a cheaper alternative, discard the child's payment as soon as even one extra wall is needed.

The decision uses the ancestor locations, heights and endpoint data only. It uses no test of the unobserved child path. Removing a redundant wall leaves the conditional law unchanged. The zero option is valid by nonnegativity. Once a wall has been proved redundant, restricting all the remaining tests to a subinterval preserves the implication.

For a signed winner of height $m$ on $[a,b]$ the upper wall on its middle half is
$$
 U(x)=P_{a,b}(x)-\tfrac12(x-a)(b-x)+m\sqrt{(x-a)(b-x)/(b-a)},
$$
where $P$ interpolates the noise endpoints. Put $U=+\infty$ elsewhere. Every active wall has the same quadratic term $x^2/2$, including the initial contact walls after expanding their radii. On any common domain, pairwise intersections thus reduce to
$$
 f(x)+c\sqrt{Q(x)}+d\sqrt{R(x)}=0
$$
with $f$ affine and $Q,R$ quadratic. The candidate roots satisfy $(f^2-c^2Q-d^2R)^2-4c^2d^2QR=0$. This gives a practical **continuum geometry test** by isolating quartic roots, checking the unsquared signs, and treating domain edges separately. Coincidences and parameter boxes where the test is inconclusive need separate treatment or a conservative loss. The pilot checks only mesh sites. It assigns ties between the two extra candidates to the departing endpoint wall. This can discard a child unnecessarily if the other candidate alone would suffice.

## 2. Stop at a nonpositive signed maximum

Use the [two-test payment](cart-signed.md#6-a-sharper-integral-using-the-height-of-the-negative-peak) $q_2$. Write $b=l^3/12$, $a=\sqrt{9b/16}$, $G$ for the bias gain, $m=\max D$, $v=-\min D$ and $z$ for noise at the signed winner. Here $a$ is the smallest signal in the search. Put $\tau=\sqrt b-a$.

For $m>0$ pay
$$
 \min(G,z^2)1_{v<m}+G1_{v>\max(m,\tau)}
$$
and descend at the signed winner. For $m\le0$ **end this branch** and pay $b$ if $v>\tau$, otherwise $a^2$. Indeed the actual winning noise has magnitude at least $a+v$ and the actual full-budget prefix score at this split pays at least $\min(b,(a+v)^2)$. This is at least the old two-test contribution including descendants. On a crossing the old sum was at most $b$. Otherwise the old local payment was zero and its children could cost at most $b-G\le7b/16$. As usual, check the short cutoff first and pay zero at an unfinished depth limit. Every propagated wall now has positive signed height.

[CartSigned.lean](../lean/HaarRisk/CartSigned.lean) checks the payment sandwich in `nonpositive_stop` under the displayed noise and gain assumptions. The proof uses the actual absolute winner to justify the payment. Its location does not become a conditioning variable for subsequent searches.

## 3. The calculation to try next

On a **fixed finite grid**, let $D$ denote the probability that an ordinary pinned bridge passes the inherited tests. Let $N$ denote the expectation of the new score times that indicator, in unscaled cost units. The required mean is $N/D$ when $D>0$. At a forced tip set $N=bD$, and at an unfinished depth limit set $N=0$.

Sum over possible signed winning sites $t$ and integrate the standardized noise $z$ there against its ordinary normal density. At the prescribed ordinate check all inherited tests at $t$. Conditional on this ordinate the two interior bridges are independent. On each side impose all inherited upper tests plus the new signed ceiling $D_{\rm contrast}(x)\le m$ on the current search. Write $D_l,D_r$ for these masses and $P=D_lD_r$. Define $P_y$ by also imposing $D_{\rm contrast}(x)\ge-y$ throughout the current search, including the prescribed site. The child terms use only upper tests. The integrand for the score numerator, before the normal weight, is
$$
 \begin{cases}
 bP-(b-a^2)P_\tau,&m\le0,\\[2pt]
 \min(G,z^2)P_m+G(P-P_{\max(m,\tau)})+
 N_lD_r+D_lN_r,&m>0.
 \end{cases}
$$
For a discarded child set only its $N$ to zero. Its $D$ still uses **all** the tests needed to identify the parent winner. Ties have probability zero on the finite Gaussian grid. A check on the implementation is that summing over sites and integrating $P$ against the normal density recovers the incoming $D$. For a deterministic lower sum, the difference $P-P_{\max(m,\tau)}$ requires either a direct lower crossing estimate or an upper bound on the subtracted mass.

In the continuum a prescribed site has zero winning probability. Use the [winning density below](#the-measure-at-the-winning-cut) with two contact derivatives and the factor $r(t)/2$ in raw transition kernels times $dt\,dz$. Do not substitute the finite-grid normal measure there. A proof needs a consistent lower integration rule for all terms, including positive crossing masses. Subtracting two lower approximations to passage probabilities is unsafe. The recursion also needs coverage of all reachable wall shapes, including arbitrarily close contacts.

**Pilot results.** The [last two cuts on four incoming states](cart-integral.md) now have a finite-grid integration check, a small integer enclosure and a comparison with contact monitoring. A coarse dominance check can miss a discard. Even with the geometry refined, an ordinary finite-grid bridge can give a different stopping probability.

**Pilot before a full calculation.** At the last one and two cuts, test the mass identity and score on actual incoming wall configurations from length 33, state 9. Compare with direct draws on the same small grid. Then enclose the conditional mean using adjacent wall bounds. Track the lost payment per terminal interval, including discarded mass and the width of the integration intervals. If this already consumes the observed margin of about 0.1, a full eight-cut enumeration at that resolution is unlikely to work.

## 4. Mesh evidence

Each row has 2,048 draws. The last column is the paired mean difference from the signed score with the new stopping rule. For the endpoint-only and three-wall columns we zero the child when the indicated representation fails on the mesh.

| Length | State | Sites per unit | Actual eight-cut | Signed with stop | Endpoints only | One extra allowed | Loss with extra |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 33 | 9 | 256 | 3.12280 | 3.11785 | 3.04764 | 3.11781 | 0.0000398 |
| 33 | 9 | 1024 | 3.18395 | 3.18053 | 3.10346 | 3.18045 | 0.0000844 |
| 33 | 12 | 256 | 3.14585 | 3.13961 | 3.06374 | 3.13954 | 0.0000673 |
| 48 | 3 | 256 | 3.14244 | 3.13842 | 3.05365 | 3.13836 | 0.0000592 |
| 48 | 9 | 256 | 3.17371 | 3.16811 | 3.08388 | 3.16802 | 0.0000946 |
| 96 | 4 | 256 | 3.34601 | 3.32606 | 3.22100 | 3.32593 | 0.0001248 |
| 96 | 10 | 256 | 3.22415 | 3.20398 | 3.11762 | 3.20389 | 0.0000951 |

See [the rows with paired standard errors](../sim/cart/gate/walls.csv) and [sampling and reproduction details](../sim/cart/gate/README.md#how-many-ancestor-walls-matter). The seven rows were selected as diagnostics. States 3 and 4 are stress tests from an enlarged family. The finer run changes the wall approximation as well as the search mesh. At length 33 the roughly 0.06 shift in the mean is far larger than the loss from retaining just one extra wall. The experiment gives no deterministic error bar or guarantee over the continuum of incoming states.

A separate exploratory check illustrates the danger of arbitrary upper restrictions. In a scratch run on 512 free length-48 paths at mesh 128 (C++ mt19937_64, seed 4792), follow the signed tree down to 0.67, paying the full gain on every negative switch, even the small ones. This generous score averaged 3.219. At the first length at most 6 on each branch replace the subtree by an independent bridge of the same length. The mean was 3.264 for fresh draws, but only 2.443 if we accepted a draw only when its signed maximum was at most $l^{3/2}/4+0.75$. There is only one redraw stage along a branch. These artificial laws need not occur in CART. They are a warning against optimizing uniformly over all upper tests whenever history is forgotten. This scratch score gives no lower bound on the real cost. The reproducible experiments in the table use the original path throughout.

## 5. Other approaches and how to decide between them

### Charge the cost of omitting a wall

If three-wall integration is too expensive, retain just the two contacts and bound the chance of violating the extra wall. Suppose a child score lies in $[0,b]$ and its expected value under retained constraints $U$ is at least $d$. Let $E$ mean that the departing constraint passes and $r=\Pr(E^c\mid U)\le\epsilon<1$. Then
$$
 E[S\mid U,E]\ge\max\{0,(d-b\epsilon)/(1-\epsilon)\}.
$$
Indeed the discarded mass costs at most $br$ before division. [Lean](../lean/HaarRisk/CartSigned.lean) checks the algebra in `omitted_wall`. On a grid the failure test need only examine sites where the departing wall improves the retained envelope. Crossing there is increasing, so [association](cart-signed.md#2-an-upper-restriction-and-an-increasing-event) gives an upper bound by the free crossing probability. The contact limit needs justification. Try this first on the children actually discarded by the two-wall rule. For long children $b$ can make the estimate worthless even when $r$ is small.

### Use ordered incoming walls

The [winning-height comparison](#winning-heights-between-ordered-walls) below permits a backward pass at fixed location over height bands. For a numerical test, enclose both side kernels in (1) under two envelopes of the incoming history. Integrate the lower surplus over locations before comparing the proposed parent price with the child recursion. Uniform coverage of the histories remains open.

### Transfer credit between generations

The [area comparison](#what-a-missing-winner-costs-in-expected-area) gives a way to implement the following proposal with scalar conditional prices. Use the signed chord area $A(I)=\int_I(W-P_I)$ in a trial value $v(|I|)-k(|I|)A(I)$. At a split with signed noise $z$ an exact triangle-area identity gives
$$
 A(I)=A(J)+A(H)+\sqrt G\,z .
$$
Indeed the new polygon differs from the old chord by a triangle of height $z\sqrt{lp(1-p)}$. Its signed area is $l/2$ times that height. The transfer telescopes even when the selected children are dependent. For a free root the expected area is zero. At a finite horizon one must price the terminal terms, for instance by setting the area coefficient to zero there.

Test a linear program with Bellman inequalities over **reachable** endpoint configurations and both child areas. Compare with adding indicators for child maxima. This is a way to diagnose whether a rare cheap continuation can repeatedly occur along one branch. Tests on simulated rows alone give no uniform guarantee. The chief risk is that a few such moments miss the dependence on the inherited shape. The three-wall approach measures the cost of forgetting that shape directly, so it is the first one to try.

## Winning heights between ordered walls

**Paper.** At a fixed signed winning location the likelihood ratio for a tighter incoming upper wall against a looser one is **nonincreasing in the winning height**. This holds for continuous monitoring, including walls starting at the endpoints with zero gap. Consequently a family of incoming laws can be priced by one backward pass over height bands. There is no assumption that the signed height itself is independent of the earlier cuts. The proof has not had independent AI review. No human has read this.

### The measure at the winning cut

Fix a length $\ell$. On $[0,\ell]$ use the noise bridge with both pins zero and write
$$
 r(t)=\sqrt{t(\ell-t)/\ell},\quad
 D(t)=\ell r(t)/2+W(t)/r(t),\qquad
 C_m(t)=m r(t)-t(\ell-t)/2.
$$
The signed search runs on $J=[\ell/4,3\ell/4]$. Write $X,M$ for its maximizing time and maximum. An incoming wall $U$ is a finite collection of upper tests against $C^2$ functions on closed intervals of positive length. Use their minimum where several are active, and $+\infty$ for no test. Allow finite domain edges. At each end assume either no active restriction near the pin, positive slack, or one smooth effective wall starting at the pin on a positive collar. In the last case use the [contact normalization](cart-contact.md#3-deriving-the-entrance-weight), moving the pin inward by $\eta$ and dividing the unnormalized mass by $\eta$ before taking the limit. Use raw Brownian transition densities, without dividing by the free return density. Each wall has its own total mass in this convention.

For $x$ in the interior of $J$ and $C_m(x)<U(x)$, take the left and right transition kernels to the pin $W(x)=C_m(x)-e$, imposing $U$ and also $C_m$ on $J$. At the two original ends use the preceding convention. Divide each kernel by $e$ and let $e\downarrow0$, writing the results as $D_L,D_R$. The joint mass per $dx\,dm$ is
$$
                 f_U(x,m)=\tfrac12 r(x)D_L D_R .                 \tag{1}
$$
Use zero when the pin exceeds its incoming ceiling. Ignore equality and the finitely many time edges, which are null. Conditional on this pin the two sides have the product of the corresponding normalized entrance laws. In particular the pin law for a continuing signed child uses just the inherited tests and the new signed ceiling. Decisions depending on the negative peak are used for the payment only.

Here are details proving (1). On a compact subset of the strict pin region away from the edges, a common positive length collar at either side of $x$ uses just $C_m$. On each such collar use the [killed bridge formula](cart-contact.md#3-deriving-the-entrance-weight) in the direction away from $x$. Its density divided by the initial gap tends to the stated entrance density. For gaps through 1 it is bounded by $C b\exp(-c b^2+C b)$ in the finishing gap $b$, uniformly for these parameters. The proof uses bounded second derivative, with either sign, and exponential moments of the vector bridge supremum. Use disjoint collars also at the original contacts, leaving a middle transition of duration bounded below on each side. There the kernel is bounded by the free density. Coupling rescaled ordinary bridges proves continuity of the remaining integrals as the parameters move. A path touching an active smooth test in the interior without passing above it has probability zero by absolute continuity and Brownian oscillation. Values at the finitely many edges have densities. These arguments apply separately to every test, even when the minimum switches between them. Thus the kernels divided by the pin gaps converge also along varying parameters. Undivided kernels after the outer normalization are uniformly bounded even for large inner gaps, by omitting interior tests and keeping the outer collars.

The bridge on the search interval has an absolutely continuous law relative to a free bridge restricted there. Hence the signed winner is unique, is interior and avoids all fixed edges almost surely by [the bridge argument](cart-two.md). It also has strict slack at every inherited ceiling there. Test against a continuous function supported on one of the compact pin regions above. Integrate over starts $x$ of cells $[x,x+d]\subset J$ containing the winner and divide by $d$. This tends to the desired integral since almost every winner is counted for a set of starts of length $d$. Compute the integral instead by fixing $W(x)=w$, using ordinary Brownian increments $\sqrt d\,B(s)$ at times $x+ds$ across the cell, and the two outer kernels. Set $m_d$ to the winning contrast **on the cell**. Outside the cell require both signed ceilings at $m_d$ and the inherited walls. Keep the inherited tests also inside.

For fixed $x,w,B$ write $m=D(x)$, $H=\max_{[0,1]}B$. The gaps $C_{m_d}(x)-w$ and $C_{m_d}(x+d)-w-\sqrt d\,B(1)$ divided by $\sqrt d$ tend to $H$ and $H-B(1)$ by smoothness of $r$ on $J$. On the support of the test, the cell has slack under the incoming walls in the limit. The two scaled gaps are bounded by $C(1+\sup|B|)$ and $|w|\le C(1+\sup|B|)$ there, using the bounded winning height. The collar bounds thus give an integrable majorant for the product divided by $d$, including integration in $w$. Reflection gives $EH^2=E(H-B(1))^2=EB(1)^2=1$, so $E[H(H-B(1))]=1/2$. Change variables $dw=r(x)\,dm$ and exhaust the strict pin region. Inserting bounded continuous tests of finitely many ordinates on either side gives the same proof away from those times. The cylinder probabilities determine the conditional product law on continuous paths. No stopping time property of $X$ is used.

### The two comparisons

Let $U_-\le U\le U_+$, and abbreviate the three densities at a fixed $x$ by $a,g,b$. For $m_1<m_2$,
$$
 g(m_2)b(m_1)\le g(m_1)b(m_2),\qquad
 a(m_2)g(m_1)\le a(m_1)g(m_2).                                  \tag{2}
$$
First take positive gaps at contacts and use the same outer pin values for both walls being compared. Use the same gap $e$ below the winning pin at both heights. Conditional on the looser wall and the signed ceiling, increasing $m$ raises both the inner pin and all signed caps. At finitely many times, truncating to a coordinate box preserves [bridge association](cart-signed.md#2-an-upper-restriction-and-an-increasing-event). Increasing the pin tilts the density by an increasing exponential of the adjacent ordinate. Loosening the caps also increases the law in stochastic order, by conditioning the looser law on the tighter box. Thus the probability of passing the additional upper restrictions decreases. This proves the ratio comparison on each side on common positive support. A test at the pin itself can only cut off the upper end. Pass to dense grids, including all edges, multiply the two comparisons and take the entrance limits. If one wall lacks an outer contact where the other has one, moving that outer pin inward for both has the ordinary positive-slack limit for the first. Each normalization occurs once on either side of the cross-product. A zero density above the tighter pin cutoff causes no exception.

Second, let $v=-\min_J D$ and $y(m)$ be nondecreasing, for example $\max(m,\tau)$. At a fixed pin the probability of **missing** the crossing, $v\le y(m)$, is at most its value under $U_+$. Indeed this is an increasing event. Under $U_+$ its probability is nondecreasing in $m$, by the same comparison and the increasing threshold. These statements hold in the limits by stochastic order on the interiors, using a countable dense set for the lower test and including the pin. Thus in any one height band the conditional miss probability under $U$ is also at most that under $U_+$. To see this, reweight the latter law of heights by $g/b$. The covariance of this decreasing weight with the increasing probability is nonpositive by taking two independent copies. This last comparison includes the dependence of the two peaks.

The comparisons hold at a fixed location almost everywhere. They need not persist after pooling locations. One may integrate the **resulting surplus** over locations. A box of locations can also use bounds valid pointwise throughout that box.

### A backward pass over height bands

Use increasing bands covering all heights, splitting at the changes of payment. Let $a_i,g_i,b_i$ be their masses at this location, using the same three laws. Drop zero loose masses. Suppose $d_i$ bounds the surplus from below even on a miss and $e_i\ge d_i$ bounds it from below on a crossing. A surplus can include a floor for the child values and subtract a proposed parent price. Let $c_i$ bound the loose miss mass from above. The contribution is at least $x_i w_i$ where
$$
 x_i=g_i/b_i,\qquad w_i=b_i e_i-\min(b_i,c_i)(e_i-d_i).
$$
Integrating (2) over pairs of ordered bands shows that $x_i$ and $a_i/g_i$ are nonincreasing wherever defined. In particular, with $r_i=a_i/b_i$,
$$
              (r_i/r_{i-1})x_{i-1}\le x_i\le x_{i-1}.             \tag{3}
$$
Use a zero lower multiplier after loss of tight support. With common outer contact types, nested restrictions give $r_1\le x_1\le1$. Set $r_0=x_0=1$ in this case. With different normalizations only the sign of the conditional surplus at this location is used, with the unknown nonnegative factor $x_1$.

Put $V_{n+1}=0$ and run
$$
 V_i=w_i+\min\{V_{i+1},(r_{i+1}/r_i)V_{i+1}\}
$$
backwards, omitting the second term at $i=n$. The total surplus is at least $x_1 V_1$, hence at least $\min(V_1,r_1 V_1)$ with the common normalization. In fact this is the minimum for the relaxed constraints (3), since each step chooses an endpoint of its multiplier interval and later choices scale with that choice. With no tight wall comparison each lower multiplier is zero. The sign test then checks every prefix sum of the loose weights including the full sum. This permits charges that first decrease and then increase in height.

For interval inputs use the smallest allowed lower multiplier in each step. Minimize $w_i$ over the loose mass interval at its endpoints and the kink $c_i$ if present. The [rational implementation](../sim/cart/gate/witness_price.py) uses these rules. For example take tight masses $(3,2,1)$, loose masses $(4,4,3)$ and surplus rates $(3/4,-1,1)$. Separate mass intervals give $-3/4$. The ordered constraints give $+3/4$, attained at multipliers $(3/4,1,2/3)$. This illustrates the relaxation only. The [checks](../sim/cart/gate/test_witness_price.py) compare the backward pass with exhaustive endpoint choices for 81 sets of weights.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the product and finite-band comparisons in `WallStep.height_product` and `WallStep.height_bands`, the finite reweighting in `WallStep.height_passage` and the backward lower bound in `WallStep.height_min` and `WallStep.height_fold`. The hypotheses supply the likelihood order and the mass or multiplier inequalities. The continuum argument, contact limits and uniform numerical coverage are outside Lean.

## A single reference law for a box of locations

**Paper.** An upper likelihood comparison can be made uniform over both length and winning location. Only a lower approximation to the search ceiling and an upper approximation to its height derivative are needed for the comparison. The crossing calculation uses a separate upper ceiling. No human has read this and there has been no independent AI review.

Use $\ell,A,\tau,G$ as in [the two-peak calculation](cart-wedge.md#1-a-payment-for-a-small-negative-switch). Fix one of the arms ending at the winning cut. Let $p$ be its fraction of the full length, $q=1-p$, $S=2A\sqrt{pq}$, $m=S+z$ and $U=4p-1$. Here $U$ is a duration, not a wall. The actual fractions are strictly between $1/4$ and $3/4$. At this location and height the free bridge on this arm, relative to its chord and divided by $\sqrt{p\ell}$, is an ordinary unit bridge $B_0(v)$ with $v$ measured from the remote endpoint. Set $v=1/(1+Ut)$. Checking covariances shows that $B(t)=B_0(v)/(v\sqrt U)$ is standard Brownian motion. The part searched by the parent corresponds to $0\le t\le1$. Put $k=2A p^{3/2}$. Direct substitution gives the upper and lower tests
$$
 \begin{aligned}
 B(t)&\le g_z(t)=\sqrt U\,t
 \left(\frac{m}{\sqrt{q+Ut}+\sqrt q}-\frac{k}{1+Ut}\right),\\
 B(t)&\ge -\frac{y\sqrt{q+Ut}+m\sqrt q}{\sqrt U}
             -\frac{k\sqrt U\,t}{1+Ut},\qquad y=\max(m,\tau).
 \end{aligned}                                                     \tag{4}
$$
Only the upper one is imposed for the signed win. The lower one tests a miss of the negative peak on this side.

Write $F(g)$ for the upper survival probability with a constant slack $\epsilon$, divided by $\epsilon$ in the limit from above. Moving the winning pin down by $e$ introduces exactly the slack $e/\sqrt{p\ell U}$. The free transition factors give the Gaussian in $z$. Thus at fixed location the free winning density is proportional to
$$
                e^{-z^2/2} F(g_z^L) F(g_z^R).
$$
This follows from [the pin law](#the-measure-at-the-winning-cut). All omitted factors are independent of $z$. The same argument recursively gives the arm laws with the inherited upper restrictions and the new ceiling. The cut has strict slack under any other active restriction, and misses the finitely many domain edges almost surely. A surviving old endpoint keeps its contact whenever one was present. Thus every finite signed history has the indicated type of conditional laws almost surely. This recursion does not condition descendants on the outcome of the negative test.

### Lower polygons and shifts

Use a polygon $G_1\le g_1$ and a continuous, increasing, concave polygon $h\ge\partial_z g_z$ with $G_1(0)=h(0)=0$. Require these comparisons throughout the parameter box. The roof may jump at internal knots, imposing both values. Put $G_z=G_1-(1-z)h$ for $z\le1$. For $z<z'\le1$, $\lambda=z'-z$,
$$
 \frac{F(g_z)}{F(g_{z'})}
 \ \ge\ \frac{F(g_{z'}-\lambda h)}{F(g_{z'})}
 \ \ge\ \frac{F(G_z)}{F(G_{z'})}.                                 \tag{5}
$$
Indeed $g_z\ge g_{z'}-\lambda h$ and $g_{z'}\ge G_{z'}$. With positive common slack the middle ratio is the conditional mean of
$\exp(\lambda\int h'\,dB-\lambda^2\int (h')^2/2)$ under the higher roof, by translation. The stochastic integral is a nonnegative linear combination of knot ordinates by summation by parts. Conditioning on the lower roof decreases the mean by association. Use finite grids containing the knots, then continuity, then the entrance limit. For polygons the entrance limits follow directly from reflection on the first segment. This proves (5) even when the polygons are shared by a whole box.

For the construction let subscripts $-,+$ denote lower and upper box bounds. At $z=1$ bound the two terms in the bracket in (4) separately using interval endpoints and multiply by the outside factor with its sign taken into account. Interpolate the lower bounds at the knots. On $[a,b]$ the curvature is
$$
 g_z''(t)=U^{3/2}\left(\frac{2k}{(1+Ut)^3}-\frac{m}{4(q+Ut)^{3/2}}\right).
$$
If $M\ge0$ bounds this from above, subtract $M(b-a)^2/8$ from both ends of the chord. On the first segment leave zero fixed and subtract $Mb^2/2$ at $b$. The interpolation remainder gives the desired order. The upper construction uses a bound for $-g_z''$ and adds the corrections. For $h$ interpolate the exact derivative at $U_+,q_-$, which maximizes it since the derivative is $(\sqrt{q+Ut}-\sqrt q)/\sqrt U$. Add the **same** maximum upper correction over all segments to every nonzero knot, plus $10^{-8}$. This preserves concavity and monotonicity.

### Including an incoming endpoint line

For an available [first-quarter line](cart-propagation.md#2-two-endpoint-lines) with slope $H$ on this arm, $Y(1)=(\sqrt U B(1)+z\sqrt q)/(2\sqrt p)$. The reflection factor at the remote contact multiplies the density up to a constant by
$$
 R(z)=E_{g_z}\big[(2H\sqrt p-z\sqrt q-\sqrt U B(1))_+\big].
$$
Here $E_g$ uses the upper test and its normalized entrance law. Keeping only this line is a relaxation of the history. The true density relative to this law is nonincreasing in $z$ by (2).

We can charge part of the decrease of $R$ explicitly. On a band take $d_0$ with $d t\le g_z(t)$ for $d=\sqrt U d_0$. Use the lower bound on the bracket in (4) over the band and $0\le t\le1$. Put $c=(2H\sqrt p-z\sqrt q)/\sqrt U$. Given $B(1)<c$, the mean gap $c-B(1)$ under the upper test is at most
$$
                      c_+ +1.254+(-d)_+,                         \tag{6}
$$
where here $x_+=\max(x,0)$. Association with the extra terminal cap reduces this to the line $dt$. Under that line the terminal density is proportional to $(d-w)_+\phi(w)$ by reflection. If $d\le0$ and $c\ge d$, its mean gap at $d$ is at most the one at zero slope, $\sqrt{\pi/2}$, since the gap density is proportional to $u\phi(d-u)$ for $u>0$. If $c<d\le0$, the gap density is proportional to $(d-c+u)\phi(c-u)$, stochastically below $u\phi(-u)$ by their decreasing ratio. For $d>0$ lower the slope to zero at fixed $c$, increasing the gap by the same upper-wall comparison. This proves (6).

As $z$ increases within the band, first vary the weight at fixed initial roof, then raise the roof, which can only decrease the new expectation. At fixed roof the negative logarithmic derivative in $z$ equals $\sqrt q$ divided by $\sqrt U$ times the conditional mean gap (the factor $\sqrt U$ is in the denominator). Consequently a lower rate of decrease is
$$
 \beta=\frac{\sqrt{q_-}}{\max(0,\sup(2H\sqrt p-z\sqrt q))
                   +1.254\sqrt{U_+}+(-d_0)_+ U_+}.
$$
Use a smaller rate if desired. By multiplying (5) on both sides of the winner, the true height density divided by
$$
        f_*(z)=e^{-z^2/2-\int_{z_0}^z\beta(s)\,ds}
                        F(G_z^L)F(G_z^R)                         \tag{7}
$$
is nonincreasing on $[z_0,1]$. Take $\beta=0$ with no line. This comparison only concerns a single fixed location, even though (7) can be shared over the box.

### Pricing the two tests

**Computer-assisted.** The [height calculation](../sim/cart/gate/height.cpp) and [length pass](../sim/cart/gate/propagate_long.py) implement the following alternative to the signed ranges. The numerical enclosures and accounting await review. No human has read this.

For each height band bound the probability of a miss under the looser line or free law. In (4) raise the upper ceiling to the upper polygon for the band, and lower the bottom test. For the latter replace $y,\sqrt{q+Ut},m\sqrt q$ in the numerator by upper bounds and $\sqrt U$ in its denominator by a lower bound. The numerator is nonnegative whenever a miss is possible. Use $k_+,\sqrt{U_+},U_-$ respectively for the three parameters of the last term. This gives a convex lower envelope. Use its midpoint tangent on each segment, or omit that segment's lower test. Omit the whole lower test on an arm if $U_-=0$. On the arm with an inherited line also raise $c$ to a common upper bound, or drop the line. All these changes increase miss probability. For the weight $(c-B(1))_+$ the terminal likelihood ratio increases with $B(1)$ when $c$ increases, with extra support at the top. Association is preserved under the weight, since on a finite grid it is a single-coordinate factor. Thus the same comparison applies to loosening the roof and holds in the limit. For the full history apply [the second comparison](#the-two-comparisons) first.

On each arm divide an upper bound on the mass passing both polygons by a lower bound on the mass passing the same upper polygon alone. Use the same terminal weight in both. Clip at one and use one for a zero lower bound. Multiply the two bounds, using conditional independence under the relaxed law. The free comparison remains available. For lengths from 4.75 the code simply uses one.

Use the [signed payment](cart-wedge.md#1-a-payment-for-a-small-negative-switch) with the actual reserve $G-(\ell^3/12-(\sqrt{3/4}A+v)^2)_+$ on a small switch, where $v=-\min D$. The same proof works since the actual squared split noise is at least $(\sqrt{3/4}A+v)^2$. On a crossing pay $G$. On a miss use the smaller of $G,z^2$, allowing also the small-switch reserve with $|m|$ in place of $v$ when $|m|\le\tau$. Indeed on that switch $v\ge|m|$. When $m<-\tau$ a crossing is certain. Use lower bounds for these payments throughout the band. The upper miss probability then gives a constant lower conditional payment on that band.

Take $z_0$ one grid step below the downward rounding of $-\min(4,S_++\tau_+)$, with subscripts denoting upper box bounds again. Both tails outside $[z_0,1]$ pay at least $\min(G,1)$. In the left tail either $m<-\tau$ or $z<-4$, and a small switch in the latter case forces $A>4/(1+1/\sqrt{12})$, so even $A^2/6>1$. The right tail permits no small switch. For (7) use the extrema of the Gaussian and tilt separately and monotonicity of $F(G_z)$ at the band ends. For a trial price integrate the constant band payment minus price against these mass intervals, choosing the adverse endpoint according to sign. Every prefix must be nonnegative, as in [the backward comparison](#a-backward-pass-over-height-bands). Checking band endpoints suffices because the integrand has constant sign inside each band. This certifies the price conditional on the central interval for any actual history of positive central mass.

The same order implies lower bounds on $\Pr(z\le t\mid z_0\le z\le1)$ at $t=-1.5,-1,\ldots,1$. Divide the lower mass below the threshold by its sum with the upper mass above. The [child floor](cart-ranges.md#1-a-signed-bound-on-either-child) at these six upper edges decreases with $t$. Use the unrestricted sum above 1. Thus the mean child sum on the central interval is at least the unrestricted sum plus each successive drop times the corresponding lower cumulative probability. Use the unrestricted children on both tails. These are prices on the two signed descendants before observing their paths. Their errors still add as in [the length pass](cart-propagation.md#8-one-long-root), since we follow both signed children irrespective of the negative test. There is no claim about a child mean conditional on that test.

In cell $i$ of width $1/192$ let $j$ index the shorter child. Its fraction belongs to $[j/(i+1),(j+1)/i]\cap[1/4,1/2]$. The other child lies in cell $i-j$ or $i-j-1$. Take the smaller of the central and tail estimates. For each orientation and location box use the best available line or free comparison, then minimize over both orientations, all overlapping boxes and all $j$. The resulting estimate can be compared with the other complete estimates at this length.

### Enclosures for the height calculation

The numerical details here concern the command in [the reproduction instructions](../sim/cart/gate/README.md#continuous-winning-heights). Length boxes have width $1/16$, fraction boxes $1/128$ on $[1/4,1/2]$, and height steps $1/64$. All these endpoints are dyadic. Use the six segment endpoints given by the stored binary64 values of $(j/6)^2$, $1\le j\le6$. At internal knots take the intersection of the two incident tests. For the entrance coefficient of a polygon the initial density at $w$ is
$$
             2(R-w)\phi_d(w)/d
$$
with duration $d$, right roof $R$ and normal density $\phi_d$ of variance $d$. Later segments use normal increments with the Brownian bridge upper passage factor $1-\exp(-2ab/d)$ for endpoint gaps $a,b$. For two tests multiply also by the lower passage factor, including on the first segment with its initial lower gap. This gives an **upper** bound by opposite monotonicity of the two passage events under a bridge, first at positive entrance slack. Omitted lower segments impose no factor. Split the last integration at every retained line cutoff.

Here are details of the error budget, using the [22-point rule and coefficient proof](../sim/cart/two/README.md). For this analysis scale the first density by $\sqrt{d_1}$, the first step standard deviation. The first weight relative to the normal is at most $2(8.001+|N|)$ for the first standardized increment $N$. Dropping knots beyond seven marginal standard deviations costs less than $10^{-8}$ in scaled mass. On $|N|\le10$ use $36.01\cdot6\cdot 2e^{-49/2}$ and otherwise integrate the normal first moment. A retained line has cutoff between $-10$ and 10. Even with its terminal weight the cost is below $10^{-6}$ by the same argument, first restricting the absolute terminal ordinate also to 10 and using Cauchy–Schwarz on the two exceptional tails with the finite Gaussian fourth moments.

For each incident segment in its own step units, the pairs of upper bounds on absolute wall rise and panel width are $(1.601,3.491),(3.001,2.701),(8.001,1.501)$. The code uses the smaller allowed width at a shared knot. The ellipse argument of the 22-point rule with parameter 3.5 bounds the modulus of an ordinary scaled kernel by
$$
 4\phi(0)\exp\big(\max(T^2/2,2E^2+2EL)\big),\qquad
 E=w(3.5+1/3.5-2)/4,\quad T=w(3.5-1/3.5)/4,
$$
for rise bound $L$ and width $w$. Indeed the real overshoot and imaginary displacement are largest at opposite ends of the cosine range, with a convex exponent on the part with positive overshoot. This is below $180000$ in all three cases. The first kernel allows the extra factor $L+7.001+E+T$ for the linear entrance term, giving less than $3100000$ using the corresponding pair. The last linear weight on its nonzero panels costs a factor below 22, also on the ellipse.

The range at knot $j$ in incoming step units is at most $14.01j/\sqrt{2j-1}<26$. Replace integrals by quadratures from left to right. Each replacement costs at most
$$
        26^2\,\frac{4\cdot 3.5^{-44}}{1-1/3.5}\,M
$$
times the preceding mass. Here $M$ is the product of bounds for the one or two incident kernels. This follows by truncating the Chebyshev series at degree 43, integrating the uniform error over the knot and its next neighbor, and using positivity of the rule. Remaining exact transitions have mass at most one. For any terminal weight allow the factor 22 once. Preceding unweighted quadrature masses are below 19 by induction with the one-kernel estimate, starting with true mass at most $2(8.001+E|N|)$. Use preceding mass one at the first replacement. The sum before undoing the entrance scaling is below $10^{-7}$ unweighted and $3\cdot10^{-6}$ weighted. The additive allowances are $6\cdot 2\cdot10^{-6}$ and $6\cdot10^{-4}$ respectively in unscaled units, including truncation.

Use binary64 nearest rounding with correctly rounded square root, no contraction or reassociation. For clarity, the rounding allowances work as follows.

* In the wall calculations $A<5.66$, $|m|<6.67$, $q\ge1/4$, $0\le U\le2$ and each nonzero lower $U$ is at least $1/32$. The terms in the roof bracket have magnitude below 8 and the curvature terms before multiplication by $U^{3/2}$ below 16. The bottom tangent before the two outside factors uses square roots between $1/2$ and 2 and denominators $1+Ut\ge1$. Propagating $2^{-52}$ per operation gives absolute errors below $10^{-10}$ in the endpoints and the shift, including the factor $1-z\le5.016$. For instance each positive product, quotient or sum inside these formulas incurs relative error below $100\cdot2^{-52}$ by adding operation counts including repeated factors, and differences use the sum of the absolute term bounds, below 1000 even after the outside factors. The constructed $G_1$ uses the analytic corrections without padding. The two runs bracket the same $G_z$ by subtracting and adding $10^{-8}$. For a miss, the stored increased roof is itself used in both integrals. Bottom tangents are rounded down by $10^{-8}$. The intercept is rounded up before division, selecting the denominator by sign, and increased again before clipping. The rate is capped at one and decreased by $10^{-8}$ with the denominator enlarged by that much. The positive denominator before enlargement is at least $1.254/\sqrt{32}$. Payment and switch comparisons have $10^{-8}$ padding too, with $G$ and $\ell^3/12$ below 43.
* Use the [rational root and weight check](../sim/cart/two/gauss.py). The spacing of each panel is formed once from the whole interval between successive stops. Its relative error is below $10^{-14}$ and a computed node has absolute error below $10^{-13}$ including stored-node error. The standardized gaps have magnitude at most $(24+7.001)6.001<187$ and the absolute standardized increments are below 85. Thus the exponent errors are below $10^{-9}$ for reflection and $10^{-10}$ for the Gaussian. More explicitly each gap in step units changes by at most $7\cdot10^{-13}$, and in a normal argument both endpoints can move, with the sharper increment bound $7.001(2j-1)/\sqrt{2j-1}<24$. The relative arithmetic error for products and step divisions is below $10^{-14}$. As in the 22-point calculation, `falloff` clips at 40, takes a degree-six Taylor expansion at scale $1/4096$ and squares twelve times. Its absolute error is below $3\cdot10^{-12}$ including a possible tiny negative argument due to gap rounding. These errors fit the $10^{-8}$ and $10^{-10}$ corrections to the passage and normal factors, and the linear entrance and terminal factors use $10^{-9}$ and $10^{-10}$ respectively.
* Exact weights differ relatively from stored weights by at most $10^{-12}$. There are at most 512 nonnegative terms in any dot product. The relative $10^{-10}$ per step and $10^{-9}$ on final sums cover the remaining operations including the normal constant. Even counting underflow as an absolute error $10^{-300}$ per operation is immaterial for these six steps. There is no subtraction of successive survival probabilities. Ratios are clipped before multiplication into the extra payment. The allowance of 0.01 in millionth units covers division, multiplication and subtraction there. The two band weights use $10^9\pm1$ before rounding out to integers. The tilt exponent sums at most 321 terms at most $1/64$ with absolute error below $10^{-11}$, covered by the exponential padding. A common height width cancels. With entrance bounds below 1001, each integral weight is below $2\cdot10^{15}$. The cumulative sums fit signed 64 bits, and the signed surplus and scaled cumulative numerators fit 128 bits. The remainder of the length pass uses Python integers.

## Why pointwise prices alone cannot reach three

**Computer-assisted.** Even with exact continuous integration and a line at **both** endpoints, the following relaxation cannot certify 3. Its normalized prices, including the common root unit, are **below 2.856** at lengths $16\cdot2^n$. This is an upper bound on a class of proofs. It gives no upper bound on the true CART risk. The artificial ceilings used in the proof need not occur in any CART history. There has been no independent AI review. No human has read this.

### The relaxation

Let $0\le V(\ell,H,K)\le b_\ell=\ell^3/12$ be measurable raw prices excluding common noise. The state records just two [first-quarter lines](cart-propagation.md#2-two-endpoint-lines), allowing $+\infty$ for an absent line. Require each price to work under **every** collection of upper restrictions of the type in [the pin law](#the-measure-at-the-winning-cut) implying the specified lines. Require the following test at almost every signed winning fraction $p$, under each such law. With $z$ the standardized noise at the signed winner, allow an amount
$$
 \begin{cases}
 b_\ell & \text{on a negative win},\\
 \min(b_\ell,z^2+V_L+V_R) & \text{on agreement}.
 \end{cases}                                                       \tag{8}
$$
The conditional expectation must be at least the proposed price. Here $V_L,V_R$ are the prices on the two children with lines obtained from the parent lines, the signed cut and the height. Use lines implied by those constraints alone, or any weaker lines. Allow the best such choice. In particular the new line may use the exact geometry of the signed ceiling. The usual signed payment with both child prices is bounded by (8), since their sum is at most $b_\ell-G$. Stopping on a nonpositive signed maximum is covered too.

The requirement includes free **state** prices, which in this relaxation have to be valid regardless of omitted restrictions. One can escape the requirement by using the actual free law at an initial root, integrating a surplus over locations, passing information about older walls or otherwise restricting the possible histories. The [combined long-root calculation](cart-propagation.md#8-one-long-root) already has estimates which integrate over locations. This obstruction concerns a proposed replacement using only pointwise tests.

### An adversary at a nearly balanced split

Use the two lines themselves with slopes $H,K$, and as an additional upper test require $M\le A+c$. The extra test truncates the height density **exactly**. At the midpoint $z\le c$. In (4) take $p=q=1/2$, $U=1$, $m=A+z$. For either slope $H$ put
$$
 x_H(z)=\sqrt2H-z/\sqrt2,\qquad
 W_H(z)=F(g_z)\,E_{g_z}(x_H(z)-B(1))_+ .
$$
The density in $z$ is proportional to $e^{-z^2/2}W_H(z)W_K(z)$. All these laws have positive mass. At each end the test has positive width, with an ordinary bridge between the two contacts. A path passing strictly below all interior tests has positive probability in the entrance law.

For an arm inheriting the old slope $H$, any output slope at the old endpoint is at least $(H-z/2)/\sqrt2$ by the [chord transformation](cart-propagation.md#9-two-lines-in-the-82-range-calculation). At the new endpoint it is at least
$$
   8R(r-R)A_s+2(R-3r/4)z,\qquad
   R=\sqrt{15/32},\quad r=1/\sqrt2,\quad A_s=A/\sqrt8.             \tag{9}
$$
Use the [parent inequality](cart-parent.md#1-geometry-at-the-common-endpoint) before any relaxation, at the quarter point from the cut. The known parent lines end outside this quarter and the signed search misses the quarter from the old end. There is no smaller implied ceiling there. To see necessity, paths can approach either cap arbitrarily closely at that quarter point while strictly satisfying the other interior inequalities, by the support of an ordinary bridge on a compact interior interval. The argument also works near balance. The formulas there are continuous in fraction, length, noise and the old finite slope.

Here and below, an upper bound at $(\ell,H,K)$ bounds the limsup of prices as lengths approach $\ell$ and incoming slopes have lower limits at least $H,K$. To prove such a bound for any sequence, impose the adversarial lines with slopes the minima of the incoming slopes and the two targets. They converge to the targets. At each length choose a fraction passing the test arbitrarily close to $1/2$, with the fractions converging to $1/2$. The density is positive near the midpoint since sufficiently low pins have strict slack. This use of the midpoint is valid even if the test fails at the midpoint itself.

Indeed the arm masses converge for almost every $z$ by the contact construction or (4). For the agreement test include the bottom wall with $y=m$ when $m>0$. Its initial gap is strictly positive and touching in the open interval without crossing has probability zero. At $m<0$ a negative win is certain. The single height $m=0$ and the truncation edge do not affect the integral. On a small parameter neighborhood the upper roof for $z\le c+1$ is bounded by a fixed line through zero, so reflection dominates both weighted masses by a constant times $1+|z|$. Thus the normalized densities converge by domination. Apply the child limsup bounds to (8) at each fixed $z$, using reverse Fatou with the bias bound. This proves the claimed interpretation inductively from the bias bound at length 2. Bounds at different slope thresholds may be minimized. No continuity of the prices themselves is required.

### Bounding negative wins from above

For $m>0$ a negative win requires a crossing on at least one arm. The lower wall in (4) with $y=m$ is convex, so its chord gives the necessary event
$$
 B(t)\le-\alpha-\beta t\quad\text{somewhere},\qquad
 \alpha=1.414m,\quad\beta=0.517m+0.353A .
$$
Take any $\nu>0$. With the upper test and the terminal weight imposed, the unnormalized crossing mass on this arm is at most
$$
 e^{-\nu\alpha-\min(0,\nu\beta-\nu^2/2)}
 \ F(g_z+\nu t)\,E_{g_z+\nu t}(x_H(z)+\nu-B(1))_+.                 \tag{10}
$$
First use positive entrance slack. At the first hit, the exponential martingale with parameter $-\nu$ is at least the reciprocal of the displayed exponential. Conditional on the path to that time, the remaining exponential factor has mean one. It is decreasing in the remaining Brownian increments, as are the remaining upper test and terminal weight together. Association therefore bounds the tilted surviving mass from below on the hit event. Drop the hit condition and translate by $-\nu t$ to obtain (10), then take the entrance limit. This use of a stopping time is on a Brownian arm, after fixing the signed pin.

Use the affine majorant
$$
          g_z(t)\le t(0.165 A+\max(0.708z,0.517z)).
$$
Indeed the coefficient of $A$ in $g_z(t)/t$ is
$\sqrt2(1/(1+w)-1/(1+w^2))$, increasing on $1\le w=\sqrt{1+2t}\le\sqrt3$ by differentiation. The coefficient of $z$ is between 0.517 and 0.708. For an affine roof of slope $d$ the entrance density at the last knot is $2(d-u)_+\phi(u)$. With weight $(e-u)_+$ and $d,e\ge0$, its integral is
$$
 2\big((1+de)\Phi(\min(d,e))+\max(d,e)\phi(\min(d,e))\big)
 \le 2(1+de+0.4\max(d,e)).
$$

### Three finite prices

The [upper calculation](../sim/cart/gate/height.cpp) uses $c=3/4$ at lengths 4, 8 and 16. At length 2 give the full stopping bias. The table lists upper bounds rounded up for equal incoming slopes. All sixteen ordered slope pairs at each length enter the computation.

| Length | Slopes in order | Upper bounds on the diagonal |
|---:|---|---|
| 4 | $-0.375,-0.125,0.075,0.25$ | 2.913, 2.567, 2.373, 2.249 |
| 8 | $-0.25,0.125,0.375,0.625$ | 6.132, 5.476, 5.276, 5.152 |
| 16 | $0.25,0.625,1,1.5$ | 11.742, 11.289, 11.081, 10.962 |

Here are the checks for this column. Use bands of width $1/128$ from $-8$ to $3/4$. For each arm bracket $W_H$ using the lower and upper roofs and the two extreme terminal cutoffs separately. Use (10) with lower $\alpha,\beta$ and $\nu=\beta+\max(\alpha,\beta)$, or charge the entire arm mass if the band meets $m\le0$. Multiply each crossing bound by the other arm's upper mass and sum, clipping at the upper product. Round both outgoing slopes down, using $0.12298 A_s+\min(0.30865z,0.30864z)$ for (9). For each child use any available upper bound, including the bias. Let $d$ be the resulting upper payment on agreement, capped at $b_\ell$. Integrate (8) minus a constant $a$, taking $a=1.3333333,4.4,10$ respectively. Use the adverse product mass for $d-a$ and add $(b_\ell-d)$ times the crossing mass bound. Use the adverse Gaussian endpoint for each term. Divide the positive part of the upper sum by the lower total mass and restore $a$.

The [same enclosures](#enclosures-for-the-height-calculation) apply with ten segments, $p=1/2$, $U=1$, $A\le16$, $|m|\le16.75$. The maximum knot range in incoming step units is now below 33. The same replacement calculation with ten terms gives scaled errors below $10^{-7}$ unweighted and $3\cdot10^{-6}$ weighted. The standardized gaps are below 311, giving reflection exponent errors below $5\cdot10^{-9}$ and still inside the $10^{-8}$ allowance. Normal increments are below 31 in step units. The formula inputs for the roofs still have denominators at least $1/4$ before the positive powers and the same $10^{-8}$ padding suffices. For (10) the code lowers the two chord coefficients by $10^{-8}$ and increases the two affine parameters by at least that much relative to their unpadded expressions at the computed tilt, allowing for rounding. The tilt itself can be any positive number. All terms of its exponent have magnitude below 2000. The extra $10^{-8}$ decrease of the decay exponent and $10^{-10}$ increase of the exponential cover rounding.

The unnormalized denominator after applying the band width exceeds 0.01, checked. On $z<-8$ each weighted arm is bounded by $10|z|$ using the affine estimate with slope 2.64. Thus the omitted contribution to the quotient is below $10^{-6}$ by integrating $100b_\ell z^2 e^{-z^2/2}$. For the outer sums the upper mass times bias summed over the bands is less than 10000 times the lower mass, checked. The operations after the directed arm bounds involve at most 1120 additions per sum with factors of magnitude bounded by the bias or by the mass bounds. Even allowing $10^{-11}$ times the upper summed mass times bias covers rounding by the ordinary absolute sum bound, including the two subtractions against $a$ and $b_\ell$. Add $10^{-5}$ to each price before using it at the next length. This gives
$$
                          V(16,0.625,0.625)\le11.30.              \tag{11}
$$

### All remaining doublings

For $\ell=32,64,128,\ldots$ set $H=K=A/12$ and $c=1/2$. Write $R(z)=W_H(z)/F(g_z)$. The mean terminal ordinate under $g_z$ is nonpositive by association, so $R(z)\ge(2H-z)/\sqrt2$. For $z'=z+\delta$, $\delta>0$, the law under $g_{z'}$ is stochastically below the law under $g_z$ translated upwards by $\delta\partial_z g_z$. Indeed after subtracting this translation the change of measure on the original upper test is a decreasing exponential weight as in (5). Use concave polygonal approximations to the shift, or integration by parts for its smooth derivative. The endpoint translation is at most $0.518\delta$. Hence
$$
 R(z)\le R(z')+\sqrt{3/2}\,\delta,\qquad
 \frac{R(z)}{R(z')}\le 1+\frac{\sqrt3\,\delta}{2H-z'}
              \le \left(\frac{7.5-z}{7.5-z'}\right)^2.
$$
The first inequality uses the exact endpoint derivative $\sqrt{1.5}-\sqrt{0.5}$, and $2H\ge7.5$ for the last. As $F(g_z)$ increases, the true density on $z\le1/2$ has increasing ratio to
$$
                      P(z)=\phi(z)(1-z/7.5)^4 .
$$
It is therefore a mixture of normalized upper tails of this truncated density by layer cake. For $z^2$ the largest such mean is bounded by the larger of $1/4$ and the full mean. Indeed removing an initial segment cannot raise the full mean until the removed values fall below that mean, after which all remaining values are bounded by that mean or $1/4$. Equivalently the integral of $z^2$ minus that larger bound over any suffix is nonpositive. For lower tail probabilities use the full density.

The [rational check](../sim/cart/gate/witness_price.py) gives total mass above 0.94 and second moment after normalization below 1.201. It uses the Gaussian moment recurrence through order six, testing the four corners of the intervals for $\phi(1/2)$ and $\Phi(1/2)$. Both the numerator and denominator are affine in these two values. By the tangent to $\log P$ at $-u$ the probability of $z<-u$ is bounded by
$$
       T(u)=\frac{0.4(1+u/7.5)^4e^{-u^2/2}}{0.94(u-4/(7.5+u))}
                       \qquad(u\ge4).
$$
For the old endpoint the slope $(H-z/2)/\sqrt2$ suffices to meet the next smaller target. For (9) at length 32 the target is 0.625 and is met for $z\ge-4.25$. From length 64 the target is $A_s/12$, met for $z\ge-A/23$. Thus the extra allowance for both child biases where necessary is at most $A^2 T(u)/3<0.054$, with $u=4.25$ or $A/23$ as applicable. In the latter case $A\ge128$ and the bound is decreasing by logarithmic differentiation.

For negative wins charge the full bias additionally. On $z<-A/2$ this costs at most $4A^2 T(A/2)/3<0.0001$. Otherwise (10) with $\nu=A$ has exponential at most $\exp(-A^2/2)$. The tilted affine parameters are at most $2A$, and both tilted and ordinary arm masses are below $10A^2$ by reflection, increasing the affine parameters to $2A$ if necessary. The unnormalized integral with Gaussian factor $\phi$ is at least one on $0\le z\le1/2$ alone, using $F(g_z)\ge2\phi(0)$ and the lower bound for $R(z)$. Therefore the extra cost is bounded by $1000 A^6 e^{-A^2/2}<0.0001$. Both tail checks use $A\ge45$.

Let $V_n$ be the limsup prices just defined for the designated states at lengths $16\cdot2^n$. We have proved
$$
               V_0\le11.30,\qquad V_{n+1}\le 2V_n+1.27.
$$
This includes any free-state prices at these lengths by the definition of the limsup. Hence $V_n+1.27\le 12.57\cdot 2^n$. Restoring the common unit and using $L<3.635$ gives the claimed obstruction. The missing information is substantial even when the price keeps both lines. In particular the ceiling $M\le A+c$ used in this proof can be imposed afresh at every length in the relaxation. The true tree has to inherit its ceilings from actual cuts.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) proves this last dyadic induction in `WallStep.pointwise_limit` and the final comparison in `WallStep.pointwise_normalized` assuming the stated price inequalities and the bounds on $L$ and the sign of the price. See the [reproduction commands](../sim/cart/gate/README.md#continuous-winning-heights) for the computer-assisted steps.

## One bound across all winning locations

**Paper.** A common denominator allows the Bellman test to average over locations even when the effect of older cuts is unknown. It uses a different ordering from (2). This is a way around the requirement in [the pointwise obstruction](#why-pointwise-prices-alone-cannot-reach-three). The comparison and its application to pricing have not had independent AI review. No human has read this.

Use [the signed pin law](#the-measure-at-the-winning-cut) with two incoming upper walls $U\le V$. Let $F_U(t)$ be its total mass with $M\le t$, and $P_U(B;a,b)$ the mass with winner in a Borel set $B$ and $a<M\le b$. Use matching notation for $V$. One can normalize the two laws separately. For $a<b$,
$$
       F_V(a) P_U(B;a,b)\ \le\ F_U(a) P_V(B;a,b).                 \tag{12}
$$
In particular, relative to the mass already seen **across all locations**, every set of locations has at most its growth under the looser law. The denominator in (12) does not depend on the set $B$.

### Proof of the location comparison

First take finitely many test sites, positive slack at contacts and the same outer pins in both laws. For any $m$ impose the signed maxima cap $M\le m$ under $V$. The extra event of passing $U$ is decreasing in the ordinates. Its probability in this capped law is $F_U(m)/F_V(m)$, in a common unnormalized convention. This is nonincreasing in $m$ by association, since passing the smaller signed cap is another decreasing event.

Now fix the ordinate at one search site $x$ to its largest allowed signed value $C_m(x)$. If this violates $V$ the site contributes nothing. Otherwise the chance of passing the extra restrictions at this pin is at most the preceding ratio. Indeed, conditional on the ordinate, the adjoining ordinates are tilted by increasing exponentials as the pin rises. Use association in their common upper box. The extra test on the pinned ordinate itself is decreasing too. Thus the largest possible pin gives the least chance of passing the extra tests. The conditional kernels at the top are understood as limits from within the box, apart from finitely many equality heights which do not affect the integral.

The density for this site to win at height $m$ is exactly its ordinary pin density times the mass passing all other tests and the signed cap there. The ratio of the two winning densities is therefore at most $F_U(m)/F_V(m)$, hence at most $F_U(a)/F_V(a)$ on the band. Integrate over the band and sum over any set of sites. This argument uses the actual height of the maximum. It does not assume independent test sites.

Pass to dense grids including all domain edges. With positive slack, the monitored events converge by continuity and the maximizing sites converge almost surely by uniqueness. One may first weight the site inequality by an arbitrary nonnegative continuous function of location. The height boundaries have zero mass by absolute continuity of the search law. At contacts take the common inward pin limits used for (2). Each normalization occurs once on each side of (12). Convergence of the laws on the search follows from the endpoint collar construction even when the contact types differ. The inequalities against continuous functions give domination on all Borel sets by regularity. This proves (12).

### The band update

Suppose a lower mean $v$ has been proved under $U$ through height $a$. For the next band, use a partition of locations and lower conditional payment bounds $d_j$ on its cells, including child prices if desired. Take
$$
      0<D\le F_V(a),\qquad B_j\ge P_V(\text{cell }j;a,b).
$$
Then any $w$ satisfying
$$
                D(v-w)+\sum_j B_j\min(0,d_j-w)\ge0                \tag{13}
$$
is a lower mean through $b$. Multiply (13) by $F_U(a)$. For negative differences use (12) and for positive ones use nonnegativity. This bounds $D$ times the true surplus through $b$ from below by zero. The argument works for signed prices, and one may change the reference wall between bands if each step uses a consistent normalization.

For the largest $w$ in (13) start with mass $D$ and mean $v$. Process the $d_j$ in increasing order, adding the full mass $B_j$ at $d_j$ whenever that lowers the current mean. This gives equality in (13) because every included price is at most the final mean and every excluded price is at least that mean. Equivalently this is the sharp minimum when the rescaled band masses are constrained only to lie in $[0,B_j]$ independently. For example, with initial mean 1, $D=4$ and prices 0 and 2, each of upper mass 1, the lower mean is $4/5$. Replacing both prices by the worse one gives only $2/3$.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) proves the finite implication in `WallStep.location_band` assuming the mass comparison and (13). [The rational implementation](../sim/cart/gate/witness_price.py) uses the sorted update. [Its tests](../sim/cart/gate/test_witness_price.py) compare 27 two-band examples with all endpoint assignments.

### Computing the reference masses

With the common free bridge normalization the density per $dp\,dm$ from (4) is
$$
        \frac{\phi(z)F(g_z^L)F(g_z^R)}
             {2\sqrt{pq(4p-1)(4q-1)}} .                          \tag{14}
$$
Indeed the free transition product divided by the return density contributes $\phi(z)/r$, the pin Jacobian and crossing factor give $r/2$, and each entrance scaling contributes the reciprocal square root of its arm length times its time factor. The length cancels when changing location to a fraction. For a first-quarter line on an arm replace its entrance coefficient by the weighted one with factor $(2\sqrt p H-z\sqrt q-\sqrt{4p-1}\,B(1))_+/(2\sqrt p)$, using the same convention throughout. Unlike a pointwise comparison, (12) needs the relative constants between locations. For either orientation put the shorter fraction equal to $(1+x^2)/4$, $0<x<1$. The geometric factor times $dp$ becomes $dx/(4\sqrt{pq(2-x^2)})$, removing both singularities.

A more general simplification holds for an endpoint test written as an upper bound on $D$ inside the search, with support starting at that endpoint and a nondecreasing bound in inward distance. If the winning pin is in its support, the bound past the pin in the search is redundant. At those sites the winning height is already below it. If the pin lies beyond its support, no part reaches the other arm. Thus each such endpoint test can be imposed on its own arm when its support ends by the far edge of the search. In particular a ceiling $Y(u)\le Hu+\kappa A u^2/4$ on an initial segment gives the bound
$$
               D(t)\le 2\sqrt{t/(1-t)}(H+A-(1-\kappa)At)
$$
at inward fraction $t=u/4$ in the search. Its derivative has the sign of $H+A-(1-\kappa)At(3-2t)$. On portions without the required monotonicity one can raise the bound to its running maximum for a looser reference. This does not enlarge the original support.

## Averaging the two-line prices

**Computer-assisted.** [The calculation](../sim/cart/gate/location.cpp) uses (12)–(14) with both endpoint lines. It contributes to [the bound for one long root](cart-propagation.md#8-one-long-root). Only upper tests pass to the children. No human has read this and it has not had independent AI review.

### Using the crossing inside a location cell

Write $T=m-A$, so $z=T+A(1-2\sqrt{pq})$. Consider a box of locations and heights in one orientation. Include the same lower child sum $k$ in each of the following two prices. Use $a=k+g$ on a crossing, where $g$ bounds $G$ from below. On a miss use $b=k+d$, where $0\le d\le g$ is the [lower payment allowing a small switch](#pricing-the-two-tests). At each pin the child credit is for the unconditional mean given the signed winner, before testing the negative peak.

Let $f$ be the loose density from (14), $c$ its part on a miss, $F\le f$ and $M\ge c$. These are **pointwise** bounds in the box, expressed with a common area factor if convenient. For any proposed price $w\le a$ use one atom
$$
           B=\max(F,M),\qquad e=a-\frac{M}{B}(a-b).              \tag{15}
$$
Drop it if $B=0$. Then
$$
 B\min(0,e-w)\le f(a-w)-c(a-b).
$$
For $f\ge B$ use $c\le M$. For $f<B$ we have $B=M$ and the right side is at least $f(b-w)$. This proves the inequality in both cases.

To apply (12) pointwise in the whole band, first apply it to subintervals. The cumulative mass ratio at each subinterval's lower edge is bounded above by the ratio at the start of the band, by the same association argument. Rectangles give domination on the product space. At a pin the actual miss probability is at most $c/f$ by [the two comparisons](#the-two-comparisons). The actual conditional surplus is therefore at least $a-w-(c/f)(a-b)$. Use the density domination on the negative part, then (15). This proves (13) with the displayed atoms even if $B$ is smaller than the entire loose density. Zero loose densities carry no actual mass. If the preceding lower mass is zero, take the minimum of the earlier price and the atom prices.

**Lean, conditional.** [WallStep.location_atom](../lean/HaarRisk/CartWallStep.lean) checks the scalar inequality allowing downward rounding of $e$. The density comparison and conditional child estimates are hypotheses of the argument outside Lean.

### Using the cumulative mass at both edges

There are two improvements to (15). First, suppose also $c\le Qf$, $0<Q\le1$. Then use
$$
 \beta=\max(F,M/Q),\quad
 e'=a-\min(Q,M/F)(a-b),
$$
interpreting $M/F$ as infinity at $F=0$. In particular $e'$ is always a conditional floor. The true density pays at least $e'$ per unit mass up to $\beta$, and beyond $\beta$ the lower bound $f(a-w)-M(a-b)$ on surplus increases when $w\le a$. Thus (15) still holds with these new atoms. Use the new atom only if its rounded price improves. Round the mass up when necessary. For $Q$ use the [same-polygon comparison](#pricing-the-two-tests) independently on both arms with seven segments. The cutoff in the terminal factor is rounded up and clipped below at $-10$. For cutoffs reaching 10 use the unweighted comparison instead. Use this improvement only for $A_-<2.6$ on bands beginning between $-4$ and 1, and omit it if the two unrounded payment floors differ by at most $10^{-7}$. Round the product bound up in millionths and raise it to at least 0.01.

Second, do not charge a large adverse mass at an inexpensive cut and then forget its contribution to the denominator. For this argument fix the true **loose** law and write $D_i$ for its exact cumulative mass before band $i$. Define $v_0$ to be the tail price. Define $v_{i+1}$ by (13) with equality using the exact preceding mass $D_i$, exact loose density $f$ and pin price $l=a-(c/f)(a-b)$, omitting null pins. That is,
$$
 D_i(v_i-v_{i+1})=\int_i f(v_{i+1}-l)_+ .
$$
The cumulative masses are positive by bridge support. The unique solution lies between zero and $v_i$. By (12) and the conditional comparison these virtual values are lower means under every tighter history. In particular,
$$
 D_{i+1}(v_{i+1}-y)=D_i(v_i-y)+\int_i f(\min(l,v_{i+1})-y) .       \tag{16}
$$
This identity uses a single loose law at all heights.

Keep $r\le v_i$ and $S\le D_i(v_i-z)$, starting at $z=S=0$. Here $z$ denotes a center, unrelated to the pin noise. Let $D,U$ bracket $D_i$ and $U'$ bound $D_{i+1}$ from above. Take the ordinary atom update at $r$ with denominator $D$, giving $w\le v_{i+1}$. For any center $0\le y\le w$, the preceding term on the right of (16) is at least
$$
 \max\{D(r-y), S+\min(D(z-y),U(z-y))\}.
$$
For an atom of price $e$ and mass $B$ (original or improved), the contribution of its box is at least
$$
 F(w-y)-F(w-e)_+-(B-F)(y-e)_+ .                                  \tag{17}
$$
Indeed for $e\ge y$ use the conditional floor and the lower mass. For $e<y$ this is $B(e-y)$, covered by the negative surplus estimate above with trial price $y$. This remains true after increasing $B$ or decreasing $e$. Thus if $J$ is the sum of these lower bounds including the preceding term, we may raise $w$ to at least $y+J/U'$ when $J>0$. The implementation rounds down and caps the improvement at $r$. Carry forward the center $y$ and the larger of $J$ and $(w-y)(D+\sum F)$ using the updated $w$.

Use the smaller of the ordinary update and the rounded-up mean price of atoms below $r$ with weights $B$ as the new center, or just the update if there are none. Any choice in the displayed range works. This accounts for uncertainty in the cumulative masses as well as individual densities. It does not identify actual tight probabilities at successive pins.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the algebra behind (16), (17) and the positive-surplus division in `WallStep.recenter`, `WallStep.centered_atom` and `WallStep.centered_raise`. The density and payment bounds are hypotheses.

### Length, height and location cells

Use 192 length cells per unit from 1.5 to 12. Seed every state with the unrestricted price of the corresponding cell in the [height calculation](cart-propagation.md#8-one-long-root), rounded down in millionths. Keep endpoint slopes
$$
           -1.5,\quad j/8\ (-8\le j\le8),\quad 1.5,\quad 2,\quad \infty.
$$
There are also thirteen longer labels, repeating the slopes through $3/8$ with [reach (48)](#carrying-a-longer-constraint) at $\rho=15/32$. This gives 34 labels and 595 unordered pairs. In the default calculation the finite slopes are [slopes with a curvature correction](#carrying-curvature-to-a-smaller-interval) above length four. The same straight lines provide the reference integrals. Twelve consecutive length cells share arm and cumulative mass bounds, using the full enclosing interval for $A$. For the pin noise, payments and Gaussian factor in (14) use the finer cell. For the starting tail price the code uses the lower gain of the preceding fine cell within the group, or the group lower bound at its start. Take 64 equal boxes in $x$ in (14), both orientations, and steps of $1/32$ in $T$ between $T_0$ and 2. Take $T_0$ one step below the downward rounding of $-\min(4,1.289A_+)$.

For the starting price $C_*$ take the least sum of unrestricted child prices and $\min(4,g)$ over feasible pairs, with the lower gain $g$ used at the start. This gives $C_*\le a$ in (15) at every central pin. It works on **both** tails for every cell. The less direct case is the left tail at intermediate signal levels.

* On the right $z\ge2$ and there is no small switch. On the left either $m<-\tau$ or $T<-4$. In the first case a negative switch pays the whole gain. In the second $z<-4+0.134A$ since $1-\sqrt{3/4}<0.134$. In particular $z<-2$ throughout the table as $A\le10.4$. If $A_-\ge4.9$ even a small switch pays at least $A^2/6>4$, by [the wedge bound](cart-wedge.md#1-a-payment-for-a-small-negative-switch). If $A_+\le3.05$ the left tail already forces $m<-\tau$ since $1.289\cdot3.05<4$.
* When $A_+>3.05$ and $A_-<4.9$, check in every fine cell that
  $$
                C_*\le\min\{3A_-^2/4,(4-0.134 A_+)^2\}.
  $$
  This time pay the **entire** left-tail price for $T<-4$ directly. The actual pruning either stops, paying $4A^2/3$, or pays at least the squared noise at its winning cut. That squared noise is $z^2$ on agreement and at least $3A^2/4$ on a switch. No child contribution is required. The program subtracts $10^{-8}$ on the right before converting to millionths, covering the elementary rounding error.

In the separate pressure calculation keep only $-1.5$, the multiples of $1/4$ from $-1$ through $1$, $1.5$, $2$ and infinity, all at the original reach. Pad the integration arrays with repeated final knots at 2 and skip these copies when pricing. Use straight lines, the original local payments, no balance at a location and the weaker starting price using $\min(2,g)$. For $T<-4$ with $A<4$ the actual winning noise has magnitude at least $\sqrt{3/4}A+4-A\ge4\sqrt{3/4}$. The reserve is at least $\min(G,12-7\cdot16/12)$. With $A\ge4$ use $A^2/6$ on a small switch. This justifies the earlier local payment with both child contributions.

For parent index $i$ and shorter fraction box $[p_-,p_+]$ use every shorter index $j$ from $\lfloor ip_-\rfloor$ through $\min(\lfloor i/2\rfloor,\lfloor(i+1)p_+\rfloor)$. The other index can be $i-j-1$ or $i-j$. Minimize the child sum over these choices. For each oriented arm use the upper slope bounds from [the old endpoint](cart-propagation.md#9-two-lines-in-the-82-range-calculation) and [the new endpoint](cart-ranges.md#1-a-signed-bound-on-either-child), using the latter directly for fractions at least $1/3$. For the shorter arm the [partial-line comparison](#applying-the-short-line-at-an-actual-cut) also handles boxes starting in $[4/13,1/3)$. Round up to available slopes, allowing either constraint to be weakened. The comparison is valid with all additional upper tests still present. This justifies induction using (1) at the signed winner.

For the new endpoint intersect the slope bound with an enclosure of the exact ratio $Y(4x)/(4x)$ allowed by the parent test, for $0\le x\le1/4$. On an arm of fraction $p$, write $r=\sqrt{1-p}$, $u=\sqrt{1-p+x/(1-x)}$, $A_s=Ap^{3/2}$. The [parent inequality](cart-parent.md#1-geometry-at-the-common-endpoint) gives the upper bound
$$
 \frac{m}{2(r+u)}-A_s(1-x)
 =\frac{z}{2(r+u)}+A_s\left(\frac{r}{p(r+u)}-1+x\right).
$$
Enclose the right side at $j/32$, $0\le j\le8$. The coefficient $r/(p(r+u))$ decreases in $p$. For $m\le0$ the left side increases in $x$. Otherwise the second derivative of $1/(2(r+u))$ is at least $-2.4$. Indeed its first derivative is $-1/(4u(r+u)^2(1-x)^2)$, of magnitude at most $8/9$, and only differentiation of $(1-x)^{-2}$ contributes negatively. Add $\max(0,A_++z_+)2.4/(8\cdot32^2)$ to the largest knot bound, with $z_+$ the upper endpoint. This proves the needed upper slope even inside the intervals.

At either end keep the [longer label](#excluding-impossible-winners) when its rounded slope is among the thirteen available ones. At the new end use it only if $4(1-\rho)p_-\ge1$, with the bound of (33) and the noise term, taking the better of that price and the shorter one from the eight subintervals. At the retained end require a longer label already or $p_+\rho\le3/16$, so even (29) suffices. Here $p$ denotes the fraction of the arm being tested. To exclude a pin on the shorter arm require its incoming longer label, $p_+\le\rho$, and
$$
       H<\frac{z_-}{2}\sqrt{(1-p_*)/p_*}
          -\frac{A_+}2(p_+-1/4)-10^{-8},
       \qquad p_*=\begin{cases}p_+&z_-\ge0,\\p_-&z_-<0.\end{cases}
$$
This is a strict violation of (49) on the whole box. Keep the loose mass with the same straight quarter lines. When weakening labels one may discard the extra reach, or increase a slope at unchanged reach.

For each band take the larger of two preceding mass bounds, the preceding lower bound plus the last sum of $F$ and the direct cumulative bound below. Use (13) with (15), rounding prices down in millionths. The implementation starts by including all prices below the preceding mean. Remove those at or above the resulting mean and repeat until stable. Removing above-average terms can only reduce the mean, so removed terms never have to be reinserted. At termination the quotient solves (13) with equality. Finally maximize over complete estimates for the same cell including all weaker pairs of lines. In the default table use [the chord](#enclosing-the-two-prices-on-a-box) for the pin payments and [the local balances](#using-box-enclosures) and the [subdivision](#subdividing-the-split-payment) throughout. Brownian integrals over a group are shared. No child lies in the same group as the parent, since even three quarters of the group's upper length is below its lower length.

### Subdividing the split payment

**Computer-assisted.** In the default table refine the payment on each location and height box into eight equal areas. Divide the square-root location variable in two and the signed height band in four. Reuse both child prices and all probability bounds from the containing box. The refinement applies to the adverse terms in (13) and (17). It has not had independent AI review. No human has read this.

In each small box compute the [local floor](#using-the-crossing-inside-a-location-cell) $d'$ by the original rule on its narrower ranges for $p,T,z$, capping it at the containing lower gain $g$. With unchanged child sum $k$ and original miss bound $q$ take the larger of the original price $e$ and
$$
                k+g-q(g-d').
$$
This is still an atom with the original $F,B$ in the units before multiplying by the smaller area. Indeed the proof of (15) works with the same $a=k+g$ and $b'=k+d'$. In the improved atom rule use the same $Q$ as before. If the [chord](#enclosing-the-two-prices-on-a-box) gave a better original price, retain that price whenever it wins the maximum. Use millionths throughout, increasing the miss bound by $10^{-12}$ up to one and subtracting the integer part of its product with $g-d'$ plus one. This uses the same rounding allowances as the larger box. With a quarter band and twice as many location intervals the location and height grid arguments are still exact binary fractions.

Apply the **same** downward-rounded price shift from the preceding balance to each small box. Indeed both $s$ and $B$ are divided by eight in area units, so (52) uses exactly the original affordability test. Continue to store the old lower balance calculated with the unrefined, unshifted price, valid uniformly on the whole original location interval. For $d=g$ one entry suffices. The positive contribution in (17) uses the original sum of lower masses. In the negative terms round **both** $F/8$ and $B/8$ up to integers. This weakens the result since the coefficient of the lower mass in the subtracted quantity is $(w-e')_+-(y-e')_+\ge0$ for center $y\le w$ and shifted price $e'$. Each trial has at most $2\cdot64\cdot8=1024$ entries. The existing 128-bit bounds still hold, allowing one extra unit of mass on each entry. The raw losses for selected children and fresh integrations use the original boxes at the current node, with refined prices already incorporated below it.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the coefficient rounding and the balance shift in `WallStep.subcell_round` and `WallStep.subcell_shift`. Atom bounds and the numerical inputs are assumed.

### Two ways of bounding the preceding mass

Use (4) on each arm with eight segments ending at $(j/8)^2$. For $F$ use the lower polygon, without a lower wall. For $M$ use the upper polygon, with the relaxed lower test at $y=\max(m,\tau)$ as in [the height calculation](#pricing-the-two-tests). When $A_-\ge2.6$ omit the lower test altogether. For the knot enclosures of the upper test divide each fraction interval into eight equal parts and enclose
$$
 \sqrt U\,t\left[T\psi+A\left(\psi-\frac{2p^{3/2}}{1+Ut}\right)\right],
       \qquad \psi=\frac1{\sqrt{q+Ut}+\sqrt q}.
$$
Here $q+Ut$ is affine in $p$ and $p^{3/2}/(1+Ut)$ is increasing. The separate curvature bounds still use the full box. The weight in (14) is a positive part with intercept $H-z\sqrt q/(2\sqrt p)$ and coefficient $-\sqrt U/(2\sqrt p)$ on $B(1)$. Enclose each coefficient separately, reversing the choice for negative ordinates. Split the terminal quadrature at zero and at all the roots. The free arm uses weight one.

The second bound avoids adding many small lower estimates. Use the duration-four bridge with ordinate $Y$ and integrate below
$$
 C(u)=(A+T)h-Ah^2,\quad h=\sqrt{u(4-u)}/2,\qquad 1\le u\le3 .
$$
For the direct lower bound at a band edge use that value of $T$ and $A_-$ for $A$, since $h-h^2\ge0$. Use eight equal segments and subtract the chord error using
$C''=A/2-(A+T)/(4h^3)$ and $0.649<h^3\le1$. Multiply the first and last free unit normal densities by $(H-Y(1))_+$ and $(K-Y(3))_+$ when present. Reflection on the outer quarters gives exactly these weights in the normalization of (14). At the middle knot multiply the two incoming densities, integrate once there and divide by $\phi_4(0)=\phi(0)/2$. Symmetry saves half the transitions. Restrict all knot ordinates to $[-7.00000001,C_{\rm polygon}]$. For an upper mass bound use $A_+$ and raise each chord by the upper correction using a lower bound on $C''$. Include the omitted lower tail in the error allowance.

### Numerical allowances

Use [the height error estimates](#enclosures-for-the-height-calculation) with the following parameters. Here $A<10.4$, $|m|<12.4$, $|z|<4.04$, and any positive lower $U$ is at least $1/4096$. All fraction endpoints and knot times are dyadic. In the bottom tangent the two terms after division by $\sqrt{U_-}$ have combined absolute sum below 3000, using $q+Ut\ge1/4$ and $U\le2$. An absolute error under $10^{-9}$ follows with the same $100\cdot2^{-52}$ relative allowance on each positive subexpression, bounding differences by absolute sums. Roof, terminal intercept, slope and payment bounds use $10^{-8}$ padding. For the terminal factors the error in the coefficient of $B(1)$ costs less than $10^{-12}$ on the retained interval. Treat the computed affine pieces as exact before evaluating them. Rounding their roots changes the positive part on the affected tiny intervals by less than $10^{-12}$, covered by the terminal allowance. The two factors of the geometric denominator in (14) are bounded away from zero after substitution.

The conditional comparison uses the same relaxed polygon for both integrals with the chord padding already in place, as in the height calculation. Use $10^{-10}$ upward padding of the resulting ratios, capped at one. The arm calculations have at most 768 nodes per knot, with the same bounds on step sizes and rises as in the ten-segment calculation above. A terminal weight is bounded by $6+|B(1)|$, within the same factor 22 on the ellipse. The tail bound with eight steps is below $2\cdot10^{-8}$ in scaled mass without the weight and below $10^{-6}$ with it. The same $2\cdot10^{-6}$ and $10^{-4}$ allowances per segment suffice after undoing the scaling. For the direct cumulative calculation each rise in step units is at most 3, checked, and widths are at most 2.701. Each scaled kernel is bounded by 41000 on the ellipse. A terminal factor costs at most 12 there. The mass preceding each replacement is below 3 by the one-kernel bound, starting with $2+E|N|$ for a standard normal $N$. Thus for the nine replacements the total error is below
$$
 5.02\cdot29^2\cdot\frac{4\cdot3.5^{-44}}{1-1/3.5}
 \cdot41000^2(12^2+8\cdot3\cdot12)<10^{-7}.
$$
The first replacement allows both terminal factors. Subsequent ones already include the left factor in the preceding mass. Apply the $10^{-10}$ correction to the Gaussian exponential and terminal gaps, $10^{-8}$ to reflection, $10^{-10}$ relative per step and $10^{-9}$ relative before the final absolute correction of $2\cdot10^{-7}$, with sign chosen for the required direction. For the lower sum also omit computed terms more than eight step deviations away. In the upper sum the neglected tail at the nine knots costs less than $4\cdot10^{-9}$. With $X$ the maximum absolute ordinate the weights are bounded by $(2+X)^2$. Bound this on $X>7$ by the sum of $(2+|Y|)^2$ over individual ordinates with $|Y|>7$, using variance at most one.

Omit the common mass multiplier $1/(4\cdot32\cdot64\sqrt{2\pi})$ in (14), using just one orientation and halving the direct cumulative mass when the two lines agree. For conversion use $2.50662827<\sqrt{2\pi}<2.50662829$. Scale $F,M$ by $10^9-1,10^9+1$ and round outwards as above. The program checks unscaled box weights below $10^7$ and direct cumulative values below 100. Each converted individual mass fits signed 64 bits. At most $193\cdot128\cdot8$ atoms of mass at most $2\cdot10^{18}$ after allowing the factor 100 from $Q$ with prices below $10^9$ in millionths fit the signed 128-bit sums and products. The length recursion then uses Python integers. See [reproduction](../sim/cart/gate/README.md#averaging-winning-locations).

## Carrying the surviving mass down the tree

**Paper.** The [common denominator](#one-bound-across-all-winning-locations) controls growth within one search. There is a second constraint **between successive searches**. A cheap continuation obtained by imposing extra tests may describe only a small part of a child's reference law. That same fraction enters the parent integral. We can retain this information without keeping the forgotten tests as state variables. This argument has not had independent AI review. No human has read this.

### A curve in place of one price

Use a reference history $V$ of upper tests as in (1). Compare with any tighter history $U$ **with the same contact types** at the outer ends. This includes discarding interior tests while keeping both endpoint constraints with their actual domains. Use common inward pins and entrance normalizations. Write $Z_U,Z_V$ for total masses before dividing to probability laws. Then $s=Z_U/Z_V$ lies in $[0,1]$. If a contact is forgotten altogether this ratio need not make sense. In that case use a uniform conditional bound for that child.

Seek a lower curve $P_V$ with $P_V(0)=0$ and
$$
                 P_V(s)\le s\,E_U[\text{residual cost}].
$$
The residual excludes the common endpoint increment. A uniform lower price $l$ gives the line $P_V(s)=ls$. Conversely a verified curve gives $P_V(1)$ for the reference law itself. In particular the root always uses mass one. Curves can be maximized pointwise.

Use (1) under $V$ and denote the resulting **probability** law of the signed pin by $\pi$. On each arm $j=L,R$ let $V_j$ be the exact tests after this pin, including the new ceiling. Choose a computable reference $W_j$ looser than $V_j$, preserving the contact types. For example retain the new ceiling and the constraint from the continuing endpoint and forget the departing endpoint's constraint. Use the exterior data only. Define
$$
 a_j=Z_{V_j}/Z_{W_j},\qquad
 Q_j(x)=P_{W_j}(a_jx)/a_j .
$$
These ratios compare masses with the same endpoints and normalizations. They are positive for $\pi$-almost every pin. If $P$ is convex a positive lower bound for $a_j$ can be used, since $P(t)/t$ is nondecreasing. Where the lower bound vanishes use a uniform line.

Let $d$ be a lower bound on the **conditional mean local payment** at the signed pin for all tighter histories. The crossing comparison under $V$ gives such a bound. Use the same two signed children regardless of the negative test. For any real $\lambda$ put
$$
 B_\lambda=\min_{0\le x,y\le1}
       \{xy(d-\lambda)+yQ_L(x)+xQ_R(y)\}.
$$
For continuous piecewise affine input curves and measurable data we can take
$$
             P_V(s)=\sup_\lambda\left\{\lambda s+
                                \int B_\lambda\,d\pi\right\}.     \tag{R}
$$
Any finite set of slopes including zero suffices for a lower bound with nonnegative inputs and payments. Use finite expected costs, for instance with curves between zero and the corresponding bias times the retained fraction.

### Proof and two consequences

Given a pin passing $U$, write $x=Z_{U_L}/Z_{V_L}$ and $y=Z_{U_R}/Z_{V_R}$. At excluded pins set both to zero. By (1) the unnormalized pin measure for $U$, divided by $Z_V$, is exactly $xy\,d\pi$, so $\int xy\,d\pi=s$. Each child contributes at least its $Q$ at the corresponding fraction times the **other** fraction. This uses the product law under the signed pin. The negative crossing is not imposed on either child. Subtract $\lambda xy$, minimize, integrate and add $\lambda s$. This proves (R), including for a selected child by the same pin disintegration at its parent. For full pruning the induction may start at zero below any chosen length, since both children are shorter by a factor at most $3/4$ and residuals are nonnegative.

* On any rectangle of affine pieces the minimized expression is bilinear plus affine terms. Its minimum is at one of the four corners by interpolation in each coordinate. Thus each pin gives the lower convex envelope of the points $(xy,xyd+yQ_L(x)+xQ_R(y))$ over pairs of breakpoints. For finite $\pi$, scale each polygon's edge widths by its probability and sort all edges by increasing slope. This gives (R) exactly. Indeed at a fixed $\lambda$ the minimizing vertex includes just the edges with slopes below $\lambda$, allowing partial use of tied edges. The optimizing assignments of this convex relaxation need not be realizable by a single CART history.
* At $s=1$ the result is precisely $\int(d+Q_L(1)+Q_R(1))\,d\pi$. This follows directly since $xy=1$ almost surely. For (R) itself let $\lambda\to+\infty$. The integrand $\lambda+B_\lambda$ increases to this value pointwise before integration by compactness and continuity, and is nonnegative for nonnegative inputs and $\lambda\ge0$. Consequently when both exact child laws are retained, full-mass values average over the whole reference law at every step. A tight cap cannot be imposed anew for free. If $P(t)=\max(lt,vt-b(1-t))$, the loss from a missing test at full parent mass is at most $\min(v-l,b(1/a-1))$ for $v\ge l$, $b\ge0$.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the pin inequality, the corner test and integration in `WallStep.retained_pin`, `WallStep.retained_corners` and `WallStep.retained_mean`. The mass identities, probability estimates and integrability remain hypotheses.

### A finite check and the remaining integral

[The rational implementation](../sim/cart/gate/witness_price.py) with [tests](../sim/cart/gate/test_witness_price.py) gives the following example. Let $C(t)=4(t-1/2)_+$ and $D(t)=2(t-1/4)_+$. There are two equiprobable pins. The first pays zero with child curves $C,D$, retaining $3/4$ of the first child's reference and all of the second. The other pays 2 with curves $C,t\mapsto t$ and loses no mass. The output vertices are
$$
 (0,0),\ (1/12,0),\ (1/3,1/2),\ (7/12,5/4),\
 (3/4,13/6),\ (1,47/12).
$$
The test exhausts all 54 joint vertex assignments and checks every supporting segment. At full mass the loss from the discarded test is $1/3$ after averaging. This is an arithmetic example only.

For a continuous calculation, integrate upper bounds on the negative part of $B_\lambda$ using the two arm kernels. It is always nonpositive because one may set both fractions to zero. Divide by a **lower** reference mass. The important additional inputs are lower bounds on the ratios $a_j$. Try keeping both endpoint ceilings with their actual reaches, using one extra ceiling where the departing endpoint matters. Compare the accumulated loss in (R) with the price of simply dropping the affected child. No uniform numerical bound for those fractions or for (R) at the terminal contact states has been established.

## Exactly when an endpoint constraint can be dropped

**Paper.** For the two actual endpoint constraints from the previous two signed cuts, the test below decides when the departing one is redundant. In particular, if the first two chosen child fractions are both at least 0.45 and the second height is at most 0.40 times the first, **neither child loses any reference mass** from forgetting its departing endpoint constraint. In (R) both $a_j$ are then one. This conclusion is uniform in the location and height of the next signed winner. No human has read this and it has not had independent AI review.

### The test

Work with positive signed heights on continuing branches as in [the stopping rule](#2-stop-at-a-nonpositive-signed-maximum). The parent of an interval $B$ chose it with fraction $t\in[1/4,3/4]$ at height $M_0>0$. Call the cut the left end of $B$ by reflection if needed. The next signed cut, at fraction $k\in[1/4,3/4]$ from that end of $B$, has height $M_1>0$. Consider the child $I$ that keeps the left end, of length $k|B|$. Its two reference ceilings come from just these two cuts. Now take a signed pin at fraction $p$ of $I$ from the left, of height $M_2>0$. Take interior pins with strict slack at older tests as in (1). All conclusions about redundancy are relative to the indicated reference. Extra tests in a true history could imply still more.

Put
$$
 R(t)=1-1/(4t),\quad e=R(t)/k,\quad
 \phi_t(y)=\frac{\sqrt{y/(1-y)}}{\sqrt{1-t+y/(1-y)}+\sqrt{1-t}} .
$$
Define $\phi_t(0)=0$. With $x$ measured from the left of $I$, set
$$
 H(x)=\sqrt{\frac{x}{1-x}}\left(
 \frac{M_0\sqrt k}{\sqrt{1-t+kx/(1-kx)}+\sqrt{1-t}}-M_1\sqrt{1-k}\right).
$$

* On the left child discard the right endpoint constraint unconditionally.
* On the right child the left endpoint constraint is redundant exactly in these cases.

| Old reach in units of $I$ | Condition |
|---|---|
| $e\le p$ | Always |
| $p<e\le3/4$ | $H(e)\ge M_2$ |
| $e>3/4$ | $k\ge1/3$ and $M_1\le M_0\phi_t(3k/4)$ |

In particular the test for a long reach uses **no data from the current search**. The current pin still has to be feasible. To check the example in the introduction use monotonicity of $\phi_t(y)$ in both arguments and $\phi_{0.45}(3\cdot0.45/4)>0.40$, obtained by squaring. The monotonicity result below also covers the shorter reaches for this example.

### Transforming the ceilings

Set $X(u)=W(u)-u^2/2$ in physical time. The signed contrast is the chord residual of $X$ divided by the radius. On $B$ at inward fraction $y$ the first ceiling on this residual, in units $\sqrt{|B|}$, is
$$
 M_0\{\sqrt{(1-y)(1-t+ty)}-(1-y)\sqrt{1-t}\}
    =M_0\sqrt{y(1-y)}\,\phi_t(y),\qquad 0\le y\le R(t).
$$
The bound on the contrast increases with $y$. In just the same way the right endpoint ceiling on $I$ bounds the contrast by $M_1\phi_k(1-x)$ on $kx\ge1/4$. This only reaches down to $x\ge1/3$. If it reaches the left child, the test at the current pin and the new ceiling throughout the overlap imply it. This proves the first discard, valid also in the absence of any left endpoint ceiling.

For the older ceiling take $y=kx$, subtract $x M_1\sqrt{k(1-k)}$ for the new chord, and divide by $\sqrt{kx(1-x)}$. This gives $H(x)$ on $x\le e$. Wherever both endpoint tests apply, the right one implies the older one exactly when $M_1\le M_0\phi_t(kx)$, by comparison on $B$ before the chord change.

### Shape of the older bound

We need two facts about $H$ on the search.

1. If $e\le3/4$, then $H(x)\ge M_2$ on $[p,e]$ follows from the two endpoint inequalities whenever $p<e$.
2. If $M_1\le M_0\phi_t(3k/4)$, then $H$ is increasing throughout $[1/4,3/4]$, using the formula even where the ceiling is inactive.

To prove them put
$$
 w=\sqrt{(1-x)/x},\quad r=\sqrt{1-t},\quad v=1-k+w^2,\quad
 u=\sqrt{r^2+k/v},\quad J(w)=(r+u)^{-1},\quad \rho=r/u .
$$
Then $w H=M_0\sqrt k J-M_1\sqrt{1-k}$. Differentiation gives
$$
 J'=\frac{kw}{u v^2(r+u)^2},\qquad
 \frac{wJ''}{J'}=1-\frac{w^2}{v}(1+\rho)^2,\qquad
 J-wJ'=J\left(1-\frac{w^2}{v}(1-\rho)\right).
$$
Both $w^2/v$ and $\rho$ increase with $w$. At the smallest search value $w_*=1/\sqrt3$,
$$
 \frac{w_*}{\sqrt{v_*}}(1+\rho_*)
 =\frac1{\sqrt{4-3k}}+\frac1{\sqrt{4+3kt/(1-t)}} .
$$
When $e\le3/4$, $t\le1/(4-3k)$, so the last sum is at least
$(1+\sqrt{1-k})/\sqrt{4-3k}\ge1$. Thus $J$ is concave, and so is $w(H-M_2)$ as a function of $w$. This proves fact 1.

For fact 2 it suffices to show
$$
 J-wJ'> J(w_*)b,\qquad b=\sqrt{3(1-k)/(4-3k)} .
$$
Indeed the height condition gives $M_1\sqrt{1-k}\le M_0\sqrt k J(w_*)b$. This makes $H$ strictly decreasing in $w$. Minimize $J-wJ'$ for $w\ge w_*$. Its limit at infinity is $1/(2r)>J(w_*)b$. At $w_*$ use $w_*^2/v_*=1-b^2$. At any interior minimum $J''=0$, so $w^2/v=1/(1+\rho)^2$. In both cases $\rho\ge c=\sqrt{(4-3k)/(4+9k)}>2/5$ by $t,k\le3/4$. The endpoint and interior tests therefore follow respectively from
$$
 (1-c)b<c,\qquad b(1+c)^2<c(3+c).
$$
Here $16c^2 b^2=13c^2-1$. After squaring and clearing denominators the two differences are
$16c^4-(13c^2-1)(1-c)^2$ and
$16c^4(3+c)^2-(13c^2-1)(1+c)^4$.
In powers of $z=c-2/5$ the first has positive coefficients. In the second only the linear coefficient is negative, and the constant through quadratic terms sum to
$9157/15625-5224z/3125+3629z^2/125>0$.

### Necessity and sufficiency

If $e\le p$ the old constraint adds nothing on the right child. For $p<e\le3/4$, fact 1 and acceptance at $p$ give sufficiency. If $H(e)<M_2$, fact 2 forces $M_1>M_0\phi_t(3k/4)$. The right endpoint constraint is therefore weaker than the old one wherever they overlap through $e$. On an open interval just before $e$ the old bound is strictly below every retained bound.

For $e>3/4$, fact 2 gives sufficiency through $3/4$. Beyond that edge $kx\ge1/4$ when $k\ge1/3$. The right endpoint constraint then implies the older one by the comparison on $B$. Conversely, if $k<1/3$ then just beyond $3/4$ neither retained bound applies. If $M_1>M_0\phi_t(3k/4)$, the right endpoint constraint, if present there, is strictly weaker just beyond $3/4$. Either failure again gives an open interval of strict improvement by the older test. On a compact subinterval away from every domain edge, the pinned path under the retained ceilings can exceed the old test with positive probability. Indeed condition on two interior ordinates outside that subinterval with strict slack and use full support of an ordinary bridge between them. This proves necessity for equality of the masses as well as for pointwise redundancy.

**Lean, conditional.** [CartParent.lean](../lean/HaarRisk/CartParent.lean) checks the two polynomial signs and their implications in `Parent.deletion_polys` and `Parent.deletion_tests`, and the reach inequality in `Parent.immediate_reach`. The ceiling geometry, differentiation and support argument are on paper. The test uses two consecutive ancestors. If the older endpoint has survived several intervening cuts, the chord change in $H$ involves all of them.

### An endpoint surviving any number of cuts

**Paper.** There is also an exact test for **any** two positive endpoint ceilings in a signed history, allowing intervening cuts. There is at most one interior local minimum to check per smooth piece. The most recent constraint is still redundant on the child that discards its endpoint. This argument has not had independent AI review. No human has read this.

Keep the notation for $B$ and its older cut. Write $h=|I|/|B|$ and use $k$ for the fraction of the **immediate** parent occupied by $I$. Then $0<h\le k\le3/4$. In the formula for $H$ replace $k$ by $h$ in the first term and replace $M_1\sqrt{1-k}$ by the actual chord change
$$
          \Delta=\frac{X(h|B|)-P_B X(h|B|)}{\sqrt{|I|}},
$$
where the time origin is the older endpoint and $P_B$ denotes chord interpolation. This follows by exactly the same chord subtraction. The older reach is $e=R(t)/h$.

On $p<x<\min(1,e)$ test the old ceiling against the smaller retained bound. These bounds are $M_2$ through $3/4$ and $M_1\phi_k(1-x)$ from $1/(4k)$ onwards. A gap with neither test prevents deletion. Partition at these edges and at the possible single crossing of the retained bounds. In $w$ coordinates check nonnegativity of
$$
 M_0\sqrt h\,J(w)-\Delta-
 \begin{cases}
    M_2w,\\
    M_1(\sqrt{1-k+w^2}-\sqrt{1-k}),
 \end{cases}
$$
using the active smaller bound. Here $J,u,\rho,v$ in the differentiation formulas use $h$ in place of $k$. Check one-sided endpoint limits, including at $w=0$ if necessary. Closed domain edges retain both available tests, so these checks suffice at the edges too. A strict failure on a piece costs positive mass by the support argument above.

For the first expression $J'$ increases then decreases, allowing either part to be empty, by the sign of $J''$. Thus the only possible interior minimum solves $J'=M_2/(M_0\sqrt h)$ on the increasing part. For the second use $G=J'\sqrt{1-k+w^2}/w$ in place of $J'$. Its logarithmic derivative divided by $w$ is
$$
       \frac{1}{1-k+w^2}-\frac{(1+\rho)^2}{1-h+w^2}.
$$
The ratio $(1-k+w^2)/(1-h+w^2)$ is nondecreasing since $h\le k$, and $\rho$ increases. Thus $G$ also increases then decreases. Only the root of $G=M_1/(M_0\sqrt h)$ on the increasing part can give an interior minimum. This gives a scalar test in place of finding all intersections. An implementation using interval bounds can keep the constraint whenever the sign is inconclusive.

## The price of a short overlap past the search

**Paper.** In the consecutive-ancestor setting above there is a quantitative estimate even when deletion fails. It has no dependence on the current pin location. It has not had independent AI review. No human has read this.

Suppose $e\ge1$, $k\ge1/3$, and $H(x)\ge M_2$ for $p\le x\le3/4$. Use $a_R$ from (R) on the right child, keeping the latest two ceilings and dropping the older one. Let $A=|I|^{3/2}/4$. Choose $3/4<x_*<1$ such that $M_1\le M_0\phi_t(kx_*)$, and define
$$
 d=\frac1{1-x_*}-4,\quad
 g=\sqrt3\,(H(3/4)-M_2),\qquad
 b=\sqrt{1-k}\,(M_0\phi_t(k)-M_1)-A/8.
$$
For $g>0$ and $0\le bd\le g$,
$$
                         1-a_R\le \exp\left(-\frac{(g+bd)^2}{2d}\right).
                                                                    \tag{18}
$$
A larger upper bound on $d$ and smaller nonnegative $g,b$ work too if they satisfy the same inequalities. Indeed the event used below only gets larger.

### Proof

An extra test is needed only on $3/4<x<x_*$. Write $q=1-p$, $s=(x-p)/(1-x)$, $T=3-4p$. This interval in Brownian time is $(T,T+qd)$. After subtracting the right child chord and dividing by $\sqrt{q|I|}/(1+s)$ the ordinary child bridge becomes standard Brownian motion, as in (4). At time $T$ the new signed test implies an upper bound
$$
         M_2(\sqrt{p+T}-\sqrt p)-2Aq^{3/2}T/(1+T).
$$
The older ceiling at $s$ is
$$
         O(s)=\sqrt{p+s}\,H(x)-M_2\sqrt p-2Aq^{3/2}s/(1+s).
$$
Its gap above the displayed bound at $T$ is $\sqrt q\,g$.

The first term $\sqrt{p+s}H(x)$ is concave on $s\ge T$. Indeed the old ceiling in $X$ coordinates minus the current chord is concave as a function of $x$, being affine plus a positive multiple of an ancestor radius. Multiply by $(1+s)/\sqrt{q|I|}$ at $x=(p+s)/(1+s)$. This preserves concavity by using weights proportional to $1+s$ in the concavity inequality. The limit after dividing by $s$ at infinity is
$\sqrt{(1-k)/q}(M_0\phi_t(k)-M_1)$ by substitution. Hence every forward secant slope is at least this number. The last term in $O$ has derivative at least $-A/(8\sqrt q)$ after $T$. Thus the older test can only fail if, for some $0<u<qd$, the increment from $T$ exceeds $\sqrt q\,g+bu/\sqrt q$.

Conditional on the ordinate at $T$, further upper restrictions can only decrease the probability of this increasing crossing event. To justify this with both contacts first use positive gaps at both child pins. On the right portion remove the remaining upper tests by association. The resulting ordinary bridge to the remote pin, in the same Brownian coordinates, has increments of a Brownian motion plus a deterministic drift tending to zero with the remote pin displacement. This bound on increments is independent of the ordinate at $T$. Then take contact limits, using continuity of linear-boundary passage probabilities. Brownian scaling removes $q$ from the comparison.

For a standard Brownian motion on $[0,d]$ use the exponential martingale with parameter $\theta=(g+bd)/d\ge2b$. At a crossing of $g+bu$ its logarithm is at least $\theta g+u(\theta b-\theta^2/2)$, minimized at $d$. The maximal inequality gives (18). There is no stopping argument at a CART cut.

### A uniform family

**Computer-assisted.** Assume
$$
 \tfrac12\le t\le\tfrac35,\quad \tfrac12\le k\le R(t),\qquad
 A\le M_0/4,\quad M_2\le M_0/8 .
$$
Each row guarantees $a_R>0.9999$ and the other child has $a_L=1$. These are fractions in the conditional mass comparison, not estimates of how frequently the histories occur. The first row already includes genuine failures of deletion, since $\phi_{1/2}(3/8)<0.442$. For instance take $t=k=p=1/2$, $M_0=17$, $M_1=0.442 M_0$, $M_2=0.1 M_0$, $A=2$. Both historical tests have strict slack at the current pin, as $H(1/2)>0.12 M_0$ and $M_1\phi_{1/2}(1/2)>0.22M_0$. No human has read this calculation and it has not had independent AI review.

| Upper $M_1/M_0$ | Lower $M_0$ | Lower exponent in (18) |
|---:|---:|---:|
| 0.442 | 17 | 9.818 |
| 0.445 | 39 | 9.561 |
| 0.450 | 71 | 9.324 |
| 0.455 | 117 | 9.381 |
| 0.460 | 208 | 9.294 |

Here $k\le7/12$. The concavity test for $J$ holds on the search since the sum there is at least $1/\sqrt{2.5}+1/\sqrt{4+21/8}>1$. It suffices to check $H(3/4)\ge M_2$. For a row with upper ratio $c$ use
$$
 \frac{H(3/4)}{M_0}\ge
 \sqrt{3/2}\left(\frac1{\sqrt{1/2}+\sqrt{1.1}}-c\right).
$$
Indeed the first term in the bracket defining $H$ increases with $t$. Its derivative in $k$ has the sign of $\rho-3k/4$ at $x=3/4$, which is positive since $\rho^2\ge(2/5)/(2/5+7/9)>(7/16)^2$. The negative term increases with $k$ too. For $b/M_0$ use $\sqrt{5/12}(\phi_{1/2}(1/2)-c)-1/32$. Finally $x_*=4c^2/(1+c^4)$ solves $\phi_{1/2}(x_*/2)=c$, so it works across the range. [The rational check](../sim/cart/gate/witness_price.py) in `retained_overlap` uses square root enclosures, rounds the exponent down to thousandths and compares a 30-term lower sum for its exponential with 10000. Run `python3 -B -m unittest test_witness_price` in that directory.

## A full-mass calculation

**Computer-assisted.** On a fresh Brownian interval of length $R$, let $C(R)$ be expected cost per length for continuous middle-half CART, minimized over finite prunings of the grown tree. Write $L=2\sqrt[3]6$. Then
$$
 \begin{aligned}
 L C(L)&\ge3.322337,\\
 L C(R)&>3.0017 &&(2.33\le R\le5.76),\\
 L C(R)&>3.0113 &&(2.35\le R\le5.7),\\
 L C(R)&>3.0219 &&(2.4\le R\le5.66),\\
 L C(R)&>3.0487 &&(2.5\le R\le5.5),\\
 L C(R)&>3.0735 &&(165/64\le R\le165/32).
 \end{aligned}
$$
Moreover on $3\le R\le5.5$ the **total** expected cost exceeds that of the better of two and three fixed equal bins by at least 0.079200. On $2.9\le R\le5.68$ the excess is at least 0.023272 and on $2.86\le R\le5.74$ it is at least 0.004340. This comparison uses integer bin counts on the same interval. The other comparisons use the optimal equal-bin rate per length, which need not be attainable on a particular interval. The lower bounds include the common noise of mean one, just once. No human has read this and it has not had independent AI review.

The improvement over [arbitrary histories](#averaging-the-two-line-prices) comes mainly from integrating the entire root law. At $L$ this alone gives 3.319529. The remaining 0.002808 comes from applying (R) with [the largest prefix loss](#only-the-largest-prefix-loss-is-needed) to the actual selected children. A selected interval cannot in general use the full-mass price. This argument does not propagate the three-unit bound to all larger lengths.

### Charging for a missing part of a child law

Use the same length cells, bands, geometric change of variables, rounding and [atoms](#using-the-cumulative-mass-at-both-edges) as for (15)–(17). Call the conditional floor before rounding $l$ as in (16), and use $e,B$ for the chosen rounded atom, including the improvement from $Q$ when used. Use the [same starting price](#length-height-and-location-cells) $C_*$, which covers both tails. In pressure mode only, use the weaker cap with 2 replacing 4 when $A_+>3.05$. At every central pin $C_*\le a$ for the crossing price in (15). All child terms are unconditional given the signed pin, as in [the signed-tree inequality](cart-signed.md#1-follow-the-signed-winner-even-when-cart-disagrees).

For a child length cell from 1.5 onwards take a single finite line $H$ on the quarter adjoining the new contact. Use the child reference mass given by weighting its free bridge by $(H-Y(1))_+$ on the search, with no normalization to a probability. Write $f$ for its raw pin density. For $\lambda$ equal to $4,5,6,7,8$ eighths of the child's $C_*$ rounded down, form the upper sum
$$
          \eta_H(\lambda)=\sum B(\lambda-e)_+ .
$$
Include both orientations and all bands with their areas and the constant of (14). For the default calculation use the [smaller bound (66)](#only-the-largest-prefix-loss-is-needed) in place of this sum. For any tighter history with the same contacts, raw mass $Z>0$ and mean residual cost $v$,
$$
          v\ \ge\ \lambda-\eta_H(\lambda)/Z .                   \tag{19}
$$
Indeed the true pin submeasure is bounded above by $f$. The conditional mean is at least $l$, and (15) gives $f(\lambda-l)_+\le B(\lambda-e)_+$. Tails have no shortfall. Integrate to prove (19), the one-generation version of (R) with uniform prices on grandchildren. There is no normalization of $\eta_H$ by the total loose mass.

In the free parent, consider the arm of fraction $p$, length $s=pR$, duration factor $U=4p-1$. When $p\ge1/3$ the [new endpoint line](#length-height-and-location-cells) holds through the first quarter, and there is no remote contact. For a finite enclosing slope $H$ the exact child mass in the convention of (19) is
$$
                         Z=\frac{F(g_z)}{4\sqrt U}.
$$
Indeed move the contact inward by a physical gap $\epsilon$. In (4) this introduces slack $\epsilon/\sqrt{sU}$. For the quarter line the gap in $Y$ units is $2\epsilon/\sqrt{s}$, and reflection gives the weight $(H-Y(1))_+$ after division by **twice** this gap. Both use the same free endpoint density. Taking the ratio of the normalizations gives the stated factor. The comparison concerns the whole history reaching this child, here just the parent's signed test.

Use the lower free-arm coefficient from (14) and the upper endpoint of $U$ to bound $Z$ from below. Take the maximum of (19) and the ordinary line price. If the lower mass vanishes, the child is too short or no finite line is available, use just the ordinary price. Minimize the sum over feasible length pairs as before. In integer units $\eta$ omits the mass factor $1/(4\sqrt{2\pi}\cdot32\cdot64\cdot10^9)$. Thus the matching lower divisor in the program is the integer part of
$2.50662827\cdot32\cdot64\cdot10^9 F_-/\sqrt{U_+}$.
The slack in the constant covers the last floating operations, and the quotient for the loss rounds up. The divisor is checked below $10^{18}$.

### Integrating at mass one

At the root both orientations agree. Compute the atoms with the improved child sum. The local crossing and miss bounds are unchanged. Let $D_i$ be the exact free probability below the left edge of band $i$, and $D_n$ the probability below the last right edge, with bands numbered from 0 through $n-1$. For $0\le y_i\le C_*$ use the lower surplus in band $i$
$$
                   S_i=\sum [F(e-y_i)_+-B(y_i-e)_+] .
$$
For $e\ge y_i$ use $F\le f$ and $e\le l$. Otherwise use (15). Put $y_{-1}=y_n=C_*$. Then
$$
             RC(R)-1\ \ge\ C_*+\sum_{i=0}^{n-1} S_i+
                     \sum_{i=0}^n(y_{i-1}-y_i)D_i .              \tag{20}
$$
This follows by summing the band centers times $D_{i+1}-D_i$ and using $C_*$ on both tails. Only this step uses that the root law has its full mass.

Take the $F$-weighted mean of atom prices in a band rounded down and capped by $C_*$, using the cap for zero weight. Use the direct cumulative lower bound for a positive coefficient in (20) and the upper bound for a negative one. Convert probabilities to integer mass units with $2\sqrt{2\pi}\cdot32\cdot64\cdot10^9$, using the directed constants from (17) and rounding outwards. The factor 2 replaces 4 because only one orientation is summed. Convert the total signed surplus back with the upper divisor for positive sums and lower divisor for negative sums, rounding down. The previous integer size bounds apply. Take the better of this calculation with ordinary child prices and with (19).

The [reproduction command](../sim/cart/gate/README.md#averaging-winning-locations) checks $697^3<48\cdot192^3<698^3$ and the two residual prices in cell 697. For normalization multiply total costs by $3.6342\cdot192/(i+1)$ in cell $i$. On cells 446–1105, 451–1094, 460–1087, 480–1055 and 495–990 the minima rounded down in millionths are 3001748, 3011314, 3021943, 3048703 and 3073570. For the integer comparison subtract the smaller of $k+((i+1)/192)^3/(12k^2)$ for $k=2,3$. The minima in millionths on cells 576–1055, 556–1091 and 549–1102 are 79200, 23272 and 4340 respectively.

The right endpoint 5.5 for cells through 1055 follows by continuity. Couple all lengths by the same unit Brownian bridge. At a fixed length the maximizers through any fixed depth are [almost surely unique](cart-two.md#passing-to-arbitrary-depth), so uniform convergence of the contrast as length varies gives convergence of the cuts successively down this finite tree. Each child has at least a quarter of the parent length. Taking finite minima and expectations preserves continuity since residual costs are bounded by the root bias. The full residual differs from the free-frontier value through depth $d$ by at most $(R^3/12)(7/16)^d$ by summing the cubed lengths at the frontier. This tends to zero locally uniformly. The rounded normalization inequalities have positive slack at the displayed prices.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) proves the scalar submeasure step and division in (19) in `WallStep.retained_shortfall` and `WallStep.retained_slope`, and the atom and recentering steps of (20) in `WallStep.fresh_atom` and `WallStep.fresh_prefix`. The density, surplus and mass hypotheses, pin law and numerical results are outside Lean.

## How much can the child law change at a given parent height?

**Paper.** At a fixed signed winning location, if the ratio of the actual to the free parent height density is constant and positive on a height interval, both conditional child laws are unchanged in its interior. The size of the ratio itself does not enter. There is a quantitative version for the **whole** cost of perfect pruning. It uses ratios between heights and needs no positive lower bound on the absolute mass of an inherited history. No human has read this and there has been no independent AI review.

### The comparison

Use [the pin law](#the-measure-at-the-winning-cut) at a fixed interior location, away from the domain edges. Compare an arbitrary incoming upper history $U$ with no incoming tests. Both laws still impose the signed winner and its ceiling. Write
$$
        R(m)=f_U(x,m)/f_\varnothing(x,m),\qquad
        D=R(m-\delta)/R(m)-1\qquad(\delta>0).
$$
Use any height-independent normalizations, with strict slack at the winning pin at $m$ and $R(m)>0$. By (2), $D\ge0$. For each arm $j$ write $D_j$ for the analogous relative increase of its own kernel ratio. Thus
$$
          (1+D_L)(1+D_R)=1+D,\qquad D_L+D_R\le D .
$$
For one child of fraction $p$ put $q=1-p$. Measure time $t$ in this child from its remote endpoint towards the signed winner. Write $\nu$ for its law with no earlier parent tests and $\mu$ for its actual law, both **at height $m$**. The reference $\nu$ retains the exact parent ceiling. These are laws of the centered child bridge, with the chord subtracted and divided by the square root of the child length.

For any Borel event $E$ of the path on $[a,1]$, $0<a<1$, put
$$
  \lambda=\delta\sqrt{\frac{qa}{1-a}},\qquad
  k(a,q,\delta)=\frac1{\exp(\sqrt{8/\pi}\,\lambda)-1}.
$$
Then
$$
            \mu(E)\le (1+D_j)\nu(E)+k(a,q,\delta)D_j .            \tag{21}
$$
In particular the total variation distance (supremum over events) is at most $(1+k)D_j$. If $D=0$, take $a\downarrow0$ to get equality in law on both entire children. In the adversary of (8) with free incoming state and just a cap on the height, the ratio is constant below the cap. One cannot impose a further nonredundant cap on a child while preserving that ratio.

For the full residual cost $K$ on this child with bias $b$, let $v\le E_\nu K$ and set
$$
 \bar k(q,\delta)=\int_0^1 3u^2 k(u/4,q,\delta)\,du .
$$
We have
$$
            E_\mu K\ge v-D_j\{b-v+b\bar k(q,\delta)\}.           \tag{22}
$$
The loss in the **sum** over both children is bounded by $D$ times the larger brace. For $\delta=1$ we have $k(1/4,q,1)<1.72$ and $\bar k(q,1)<2.28$ throughout the middle half. For instance if $R(m-1)\le1.01 R(m)$, the sum of the two search-law distances is below 0.0272. For a balanced cut on the matched block the loss on the two full child means together is at most 0.0164, using $0\le v\le b=1/2$ on each side. These are conditional implications. No claim is made about the frequency of such ratios.

### Lowering the parent pin

First use a finite grid with common positive inward gaps as in (2). In a child's centered coordinates the incoming tests are upper bounds $B_m(t)$. When the height decreases by $\delta$, they rise by $\delta\sqrt q\,t$ wherever active. This follows from the change of chord, since the parent pin moves by $\delta\sqrt{pq\ell}$. In contrast the signed ceiling on the arm moves **down** or stays put. Its height coefficient is proportional to the concave radius minus the chord of the radius. Neither domain moves. All these comparisons use fixed gaps.

Let $X$ be the centered bridge restricted only by this signed ceiling. Denote this reference law at height $m$ by $\nu_m$. Reveal its ordinates $Y$ on a grid inside $[a,c]$, including both ends, $a<c<1$. Write $g_m(y)$ for the chance of passing all incoming tests given $Y=y$. It is a decreasing function of the revealed coordinates. Indeed the two unexposed bridges depend only on the adjacent pins. Raising one of those pins raises the restricted ordinates in stochastic order by the same exponential tilt and association as in (2). The factor on revealed sites is an upper box. Extend by zero above the reference box. Write $r_m=E_{\nu_m}g_m$.

Set $h(t)=\delta\sqrt q\,t$ on $[a,c]$. Then
$$
      r_{m-\delta}\ \ge\ E_{\nu_m}\big[g_m(Y-h)\big].           \tag{23}
$$
To see this, first compare at $y$ under the new ceiling and at $y-h$ under the old one. Extend $h$ by linear interpolation to zero at the two endpoints. It remains below or equal to $\delta\sqrt q\,t$. Subtract this extended function from the new path. On each exterior bridge this matches the old pins and leaves a tighter reference ceiling. The incoming tests are now at least as loose as the old ones. Thus $g_{m-\delta}(y)\ge g_m(y-h)$ on the new support. Finally $\nu_{m-\delta}$ is stochastically lower than $\nu_m$ by association. This proves (23).

### Enlargement under the restricted bridge

On the finite grid one can generate $\nu_m$ from independent standard normals so that each output $X(t)$ has Lipschitz constant at most $\sqrt{t(1-t)}$ in Euclidean norm. Here are details. For successive times $s<t$ the unconditioned transition is normal with center $\alpha X(s)$ and variance $\sigma^2$, where
$$
 \alpha=(1-t)/(1-s),\qquad \sigma^2=(t-s)(1-t)/(1-s).
$$
Under the ceiling weight this transition by the indicator at $t$ times the probability of passing later tests from its endpoint. This weight is log-concave in the endpoint, by integrating the log-concave density over later ordinates. Equivalently, convolving a log-concave weight with a Gaussian preserves log-concavity here. For a center $d$, the distribution of the ordinate increases with $d$ by the Gaussian likelihood ratio, and the distribution of the ordinate minus $d$ decreases by log-concavity of the weight. Thus the derivative of the log normalizer, the latter mean divided by $\sigma^2$, decreases. This proves the convolution claim by backward induction.

Use the quantile of the weighted transition at $\Phi(u)$ for a new normal $u$. The same ordering makes this quantile 1-Lipschitz in $d$. It is $\sigma$-Lipschitz in $u$. Indeed at the quantile $z$ with density $l(z)$, a supporting line to the log weight gives a Gaussian majorant tangent in value there with the same variance. For some $v$ the two integrated bounds are
$$
  \Phi(u)/l(z)\le\sigma\Phi(v)/\phi(v),\qquad
  \bar\Phi(u)/l(z)\le\sigma\bar\Phi(v)/\phi(v).
$$
Use the first when $v\le u$ and the second otherwise, by monotonicity of the two Mills ratios. This bounds the quantile derivative $\phi(u)/l(z)$. The quantiles are interior with continuous positive density. Iteration gives the claimed constants since $\alpha^2s(1-s)+\sigma^2=t(1-t)$.

For a decreasing set $A$ of $Y$, the set $\{Y-h\in A\}$ in normal input space contains the open $\lambda$-neighborhood of $\{Y\in A\}$. Indeed $h(t)\ge\lambda\sqrt{t(1-t)}$ for every revealed site. Write $w=\Pr(Y\in A)$. The Gaussian probability of the neighborhood is at least
$$
        \frac{w}{w+(1-w)\exp(-\sqrt{8/\pi}\,\lambda)}.           \tag{24}
$$
For completeness, for independent standard normal vectors $Z,Z'$ and Lipschitz $f$, integrate along $Z\cos t+Z'\sin t$ for $0\le t\le\pi/2$. The velocity is independent standard normal at each time. Absolute continuity and almost everywhere differentiability give
$$
 E|f(Z)-f(Z')|\le\sqrt{\pi/2}\,E|\nabla f(Z)|.
$$
Take $f$ to be one through distance $s$ from the initial set, decreasing linearly to zero at $s+\epsilon$. For the distance distribution function $F$ this gives $2F(s)(1-F(s))\le\sqrt{\pi/2}\,F'(s)$ at almost every positive $s$ on taking $\epsilon\downarrow0$. Integrate the log odds, using that a monotone function increases by at least the integral of its derivative. Start at $F(0)\ge w$ and take the left limit at $\lambda$. This proves (24), including the trivial extreme cases.

### Spending the increase of the ratio

For each level of $g_m$, use $A=\{g_m>u\}$ and write $w'=\Pr_{\nu_m}(Y-h\in A)$. By (24), $w(1-w')\le k(w'-w)$. Consequently, for any event $E$ of $Y$ of probability $z$ under $\nu_m$,
$$
 \Pr_{\nu_m}(A\cap E)\le\min(w,z)\le w'z+k(w'-w).
$$
The worst $z$ in the second inequality is $w$. Integrate over $0<u<1$ and apply (23). The result is
$$
       r_m\Pr_{\rm actual}(E)\le r_{m-\delta}z+k(r_{m-\delta}-r_m).
$$
At fixed positive gaps take dense test grids containing all edges and the revealed sites, revealing all grid points in $[a,c]$. The probability inequality for bounded continuous functions in $[0,1]$ of finitely many revealed ordinates follows by integration over level sets. For these functions take the grid limit by continuity, then the contact limits as for (1). In the kernel ratios the common free transition density and winning entrance scale cancel. If there is an extra remote contact the same additional normalization occurs in both $r$ terms and cancels in their ratio. Cylinder measures on compact interior intervals converge by the collar construction. The inequality extends to Borel events of these ordinates by regularity, then to $[a,1]$ by increasing finite sets dense up to the pinned endpoint and the monotone class theorem. This proves (21).

### Whole subtrees at the two pins

Here is why no depth factor is necessary in (22). On the child in unit coordinates, two paths agreeing on $[a,1]$ give costs differing by at most $b(4a)^3$ when $0<a\le1/4$. In this assertion the left endpoint value at time zero is fixed. Compare prunings down the common tree, stopping comparison at the first nodes whose search reaches left of $a$. The endpoints already known are either zero or in $[a,1]$. Each stopped node lies in $[0,4a]$, since with left endpoint $t$ and length $s$ it satisfies $t+s/4<a$. Their total bias is bounded by the stated amount. Elsewhere the minimum recursion is 1-Lipschitz in the sum of child costs. One may first truncate at finite depth and then use [the uniform depth bound](cart-blocks.md#the-recursive-problem). A common deterministic tie rule suffices.

Put $T=1+D_j$. Couple the probability $\mu$ with a submeasure of $T\nu$ of mass one. For **any finite** sequence $1/4=a_0>a_1>\cdots>a_n>0$ one coupling can be chosen with
$$
 \Pr(\text{disagreement on }[a_i,1])\le k(a_i,q,\delta)D_j
 \quad\text{for every }i .
$$
Indeed (21) bounds the positive mass of the difference of the projected measures. First match the common part of the two projections on the finest observation, $[a_n,1]$, disintegrating the path laws over that projection. Subtract those matched marginals. At each successively coarser observation repeat on the residual measures. The earlier matches subtracted equal projected masses on both sides, so the remaining unmatched first mass is exactly the positive mass of the original projected difference. Finish by pairing any unmatched portion with available second mass. All projections take values in standard Borel spaces.

Under this coupling the positive increase in **savings** $b-K$ is at most $b$. Above $b(4a_i)^3$ it requires disagreement on $[a_i,1]$. Also the second marginal contributes at most $T E_\nu(b-K)$ since savings are nonnegative. Integrate over thresholds between 0 and $b$ with arbitrarily fine partitions in $(4a)^3$, using the trivial probability bound one at zero. The upper sums converge since the clipped bounds are monotone. This yields
$$
             E_\mu(b-K)\le T(b-v)+bD_j\bar k,
$$
which is (22). Using the smaller measure on the **savings** side avoids a term of size $bD_j$ in addition to the losses already displayed.

For the constants use $q\ge1/4$, $\pi<22/7$ and
$$
 (e^x-1)^{-1}\le 1/x-1/2+x/12\qquad(x>0).
$$
After multiplication by $12x(e^x-1)$ the series difference has coefficients $(n-3)(n-4)/n!$ for $n\ge3$ and vanishes through degree two. Evaluate the right side at $x=\sqrt{7/11}\sqrt{u/(4-u)}$, a lower bound on the exponent for $\delta=1$. For the reciprocal term use $\sqrt{4-u}\le2-u/4$ and for the last use $u/(4-u)\le1/3$. This gives
$$
  \bar k(q,1)\le\frac{153}{70}\sqrt{11/7}-\frac12+
                \frac1{12}\sqrt{7/33}<2.28 .
$$
For the search take $u=1$ directly.

### A shifted pin integral

Here is a way to use (22) without estimating the ratios individually. Fix the location. Write $f(m)$ for the free density. On each arm choose a uniform lower price $l_j(m)$ and a lower price $v_j(m)\ge l_j(m)$ for the exact reference child. Choose measurable $0\le t_j\le1$ and put
$$
 h=\sum_j t_j(v_j-l_j),\qquad
 B=\max_j t_j(b_j-v_j+b_j\bar k_j).
$$
Interpolate (22) with the uniform prices and use $D_L+D_R\le D$. The extra integrated credit above the uniform child sum, with the true pin density, is at least
$$
 \int f_U(x,m)\left[h(m)+B(m)-
               B(m+\delta)\frac{f(m+\delta)}{f(m)}\right]\,dm .  \tag{25}
$$
Indeed the cost of the ratio increase is bounded by the integral of $B(m) f(m)(R(m-\delta)-R(m))$. Change variable in its first term. At excluded pins the unnormalized inequality remains valid since its right side is nonpositive there. One can use bounded inputs and weights supported on compact interior boxes where the free density is bounded away from zero, extending weights by zero. All inputs are chosen independently of the actual path once the pin is given. This is a lower bound after integration, so its bracket may be negative. It can be added to the pin payments **before** integrating the resulting surplus by (2) or (12). For a prefix ending at a height $c$, truncating the original weights above $c$ only removes negative shifted terms inside the prefix.

For a computational test, take the two uniform line prices and the exact-arm lower estimates from (19). Use $t_j>0$ only in boxes where the shifted expense can be covered at the lower height. For (23) use a free parent. A [separate comparison](#child-laws-with-a-line-already-present) permits the two-line parent density from (14) with different coefficients and corresponding reference child means. The remaining problem is to obtain enough aggregate credit under the actual incoming laws.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) proves the level-set accounting in (21), the conversion of savings in (22), the two-arm sum and the scalar shift in (25) in `WallStep.enlarged_level`, `WallStep.enlarged_savings`, `WallStep.enlarged_pair` and `WallStep.enlarged_transfer`. The stochastic comparisons, enlargement, coupling and integration are paper arguments.

### A sharp finite price using adjacent heights

**Paper.** For adjacent equal-width bands there is a backward pass that optimizes the use of (22) without having to guess the weights in (25). It is sharp for the inequalities specified here. No human has read this and there has been no independent AI review.

At one fixed location take consecutive bands $I_1,\ldots,I_n$ of width $\delta$. Use the free parent density $f$ as in (25). Set $x_i=\int_{I_i}R(m)\,dm$, deliberately **without** the density factor. These numbers are nonnegative and nonincreasing. Let $c_i$ bound from below $f$ times a conditional surplus including the two uniform child prices. This may be signed, so use an upper mass bound for a negative surplus. For $i\ge2$ take
$$
 0\le a_i\le\inf_{I_i} f h,\qquad b_i\ge\sup_{I_i} f B
$$
with $h,B$ from (25), choosing the same weights for both. One may for instance take both weights one. On the first band use $a_1=b_1=0$. Then a lower bound on total integrated surplus over the bands is
$$
       \sum_{i=1}^n c_i x_i+
       \sum_{i=2}^n \big[(a_i+b_i)x_i-b_i x_{i-1}\big]_+ .       \tag{26}
$$
Indeed the extra credit above the uniform continuation is nonnegative in expectation at each pin. It is also at least the integral of $fhR-fB(R(\cdot-\delta)-R)$ over the band, by the same argument as for (25). The subtracted difference is nonnegative everywhere. Use the better of the two bounds after integration.

Put $V_n=c_n$. For $i=n,\ldots,2$ form
$$
      V_{i-1}=c_{i-1}+\min\{0,\;r_i V_i,\;V_i+a_i\},
      \qquad r_i=\frac{b_i}{a_i+b_i}
$$
using zero for $0/0$. The minimum of (26) with fixed $x_1$ is $x_1 V_1$. Indeed for $x_{i-1}>0$ the piecewise affine function of $x_i/x_{i-1}$ has just the two endpoints and a possible corner at $r_i$ to check. If $x_{i-1}=0$ all subsequent entries vanish. The optimal ratios describe the relaxation, without asserting that they are attained by any history. As with (3), a nonnegative result certifies the contribution over those bands, leaving any omitted tails to be checked.

[The rational implementation](../sim/cart/gate/witness_price.py) returns both the value at $x_1=1$ and a minimizing sequence. For $c=(1,-1/2,-3/4)$, $a_2=a_3=1/4$ and $b_2=b_3=3/4$, it gives $3/16$ at $(1,1,3/4)$. Without the second sum the minimum is $-1/4$. This is an arithmetic illustration. The [unit test](../sim/cart/gate/test_witness_price.py) also checks feasibility, attainment and all ordered eighths in 81 three-band cases.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) proves the scalar and summed lower inequalities in `WallStep.shifted_kink` and `WallStep.shifted_fold`. The Lean indexing attaches a bonus to the preceding band and can use a final dummy band with zero bonus. The inequalities require the ordered integrals and the numerical band comparison as inputs.

### A differential inequality for a continuous height range

**Paper.** There is a local version of (26). It avoids the ratio of free densities at different heights. Its effect is to let an earlier positive surplus finance further child credit, even where the extra restrictions have unknown mass. It has not had independent AI review. No human has read this.

Keep the same fixed location and free reference. On each arm $j$ put
$$
   \gamma_j = \frac{153}{70}\sqrt{\frac{\pi}{8q_j}}\, b_j,
$$
where $q_j$ is the *opposite* fraction and $b_j$ the child bias. Write $R_j$ for the kernel ratio of that arm and $\rho_j=-(\log R_j)'$ on its positive support, almost everywhere. The loss in (22) is at most $\gamma_j\rho_j$ almost everywhere. Indeed the ratios are nonincreasing by the separate arm comparison proving (2). At a differentiability point $D_j/\delta\to\rho_j$ as $\delta\downarrow0$, and $\delta b_j\bar k_j\le\gamma_j$ by $e^x-1\ge x$ and the same integral as after (22). The term $D_j(b_j-v_j)$ vanishes. The two rates sum to $-R'/R$ where $R>0$.

Let $h_j=v_j-l_j\ge0$ with the uniform and reference lower means of (25). Let $c(m)$ be a lower bound on the conditional surplus including both $l_j$, multiplied by the free pin density $f$. On a compact height interval $[a,b]$ with integrable inputs and bounded ratios, seek a nonnegative absolutely continuous function $S$, starting at zero, satisfying almost everywhere
$$
            S'\le c+\sum_{j=L,R} h_j\min(f,S/\gamma_j).         \tag{27}
$$
Then the actual integrated surplus through any height $t$ in the interval, starting at $a$, is at least $S(t)R(t+)$, with one-sided values taken from the interval. In particular every prefix has nonnegative surplus. A nonzero starting value works too if one first supplies the credit $S(a)R(a+)$.

To see this, at a pin of positive density the true mean improves on the uniform child sum by at least $\sum_j(h_j-\gamma_j\rho_j)_+$. For each summand
$$
        h_j\min(f,S/\gamma_j)\le
            f(h_j-\gamma_j\rho_j)_++S\rho_j .
$$
Use $S\ge f\gamma_j$ or $S\le f\gamma_j$ respectively. Thus the actual surplus density is at least $RS'+SR'$ almost everywhere, including beyond the support where $R=0$. The singular part of the derivative measure of $RS$ is nonpositive, since $S\ge0$ and $R$ is nonincreasing. Integrating proves the claim, even at abrupt cutoffs. At the last endpoint one may use the left limit of $R$.

On a band of width $d$ use a constant lower bound for $c$, and replace each summand by $\min(A_j,B_j S)$ with $A_j,B_j$ nonnegative lower bounds on $fh_j,h_j/\gamma_j$. For a linear segment from $x$ to $y$ check
$$
 (y-x)/d\le c+\sum_j\min(A_j,B_j u),\quad u=x,y .
$$
These two inequalities suffice by concavity. The right side is the minimum of four affine functions $C+Du$. At $u=y$ each gives $(1-dD)y\le x+dC$, which can also give a **lower** limit on $y$. Intersect all constraints with $y\ge0$ and take the largest allowed value. This choice is optimal among continuous functions linear on each prescribed band. Increasing the starting value only relaxes both tests for a fixed end value. An empty intersection means this particular certificate failed.

[The rational implementation](../sim/cart/gate/witness_price.py) and [tests](../sim/cart/gate/test_witness_price.py) include an arithmetic example. Build surplus one at rate one, then use two bands of width $1/2$ with $c=-11/10$ and one term $\min(1/2,S/2)$. The resulting endpoint values are $0,1,3/5,1/15$. Without the term the final value would be $-1/10$. The same input on a single band of width one fails the linear-segment test. These coefficients are illustrative. They do not certify the required Brownian integral.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) verifies the scalar inequality with $a=fh_j$, $g=f\gamma_j$ and the affine interpolation in `WallStep.height_rate` and `WallStep.height_segment`. The density comparison and the bounded variation argument remain on paper.

### Distinguishing an insufficient price from a coarse mesh

**Paper.** With bounded measurable coefficients and $\gamma_j$ bounded away from zero, (27) is sharp for a precise relaxation. The test below also gives a quick necessary inequality. No human has read this and it has not had independent AI review.

Let $S_*$ solve (27) with equality from zero, permitting negative values. The right side is Lipschitz in the surplus, so there is a unique absolutely continuous solution, dominating every subsolution with the same initial value. Existence follows by contraction on sufficiently short intervals, and comparison by applying Grönwall to the positive part of the difference. Thus (27) is feasible exactly when $S_*$ never goes below zero.

For each arm independently allow a measurable choice of either term $fh_j$ or $S h_j/\gamma_j$. Write $C+D S$ for the resulting affine expression including $c$, and $P(m)=\exp(-\int_a^m D)$. Then
$$
 S_*(t)=\min_{\text{choices}}\frac1{P(t)}
                        \int_a^t P(m)C(m)\,dm .
$$
Every choice gives an upper bound by multiplication by $P$. Choosing a minimizing term at $S_*(m)$ attains equality everywhere. In the relaxed likelihood model one can therefore test just two logarithmic rates per arm, zero and $h_j/\gamma_j$. The corresponding remaining improvement is $fh_j$ or zero respectively. These choices need not be realizable by upper tests. Failure rules out the proposed surplus certificate only.

For example, since $0\le h_j\le b_j$, the slope sum is bounded by
$$
        \frac{70}{153}\sqrt{8/\pi}\,(\sqrt p+\sqrt{1-p})
           \le \frac{280}{153\sqrt\pi}<1.033
$$
using $\pi>3.14$. Any nonnegative subsolution starting at zero therefore requires **every** prefix integral of $c(m)e^{-1.033(m-a)}$ to be nonnegative. This follows immediately by replacing the two improvement terms by $1.033 S$ and integrating. This check requires no exact-arm prices.

### Enclosing the best certificate

**Paper.** With piecewise constant inputs as in the linear-segment test, both failure and success of (27) can be certified with rational arithmetic whenever the sign separates. This argument has not had independent AI review. No human has read this.

On one band let $H(s)=c+\sum_j\min(A_j,B_j s)$. Subdivide until the width $d$ satisfies $d\sum_j B_j<1$. Starting at $x$, compute the explicit and implicit Euler endpoints
$$
     e=x+dH(x),\qquad i=x+dH(i)
       =\min_{C,D}\frac{x+d C}{1-d D},                             \tag{28}
$$
where $C+Ds$ runs over the affine choices forming $H$. Indeed $s-dH(s)$ is strictly increasing, and the largest $s$ satisfying $s\le x+dH(s)$ solves the equation. The exact endpoint $y$ lies between $e$ and $i$. The trajectory on the band is monotone by uniqueness, since it cannot cross a zero of $H$. Thus $y-x$ lies between $dH(x)$ and $dH(y)$, giving the enclosure by strict increase of the implicit residual.

Both endpoints in (28) are increasing functions of $x$. Start the next band at the smaller estimate for the lower pass and at the larger for the upper. Nonnegative lower bounds at every knot certify feasibility for the given step data. A negative upper bound at any knot proves failure for those data. If the inputs were themselves only lower bounds, stronger inputs could still pass. The enclosures converge as the largest step tends to zero. Indeed writing $J=\sum B_j$, their local width at a common start is at most $d^2 J |H(x)|/(1-dJ)$ and the propagation multiplier is at most $1/(1-dJ)$. Once $dJ\le1/2$, the product of multipliers is bounded by $\exp(2\sum dJ)$. The same iteration with the constant terms bounded proves a uniform bound on all starts on a finite interval.

[The checker](../sim/cart/gate/witness_price.py) in `height_bracket` gives $[-1/5,2/5]$ on the unsplit last interval of the preceding arithmetic example. With 256 equal pieces the terminal value lies strictly between 0.2205 and 0.2225. Thus rejection of the one-segment test was due to the mesh. Changing $-11/10$ to $-2$ gives a negative upper bound even with one step. [The tests](../sim/cart/gate/test_witness_price.py) include both cases.

**Lean, conditional.** [WallStep.euler_bracket](../lean/HaarRisk/CartWallStep.lean) proves the endpoint enclosure assuming strict increase of the residual, the implicit equation and the two increment bounds. The differential equation, convergence and numerical examples are outside Lean.

### Testing a proposed price before computing child masses

For a fixed location, take the signed payment floor plus the two child prices valid under arbitrary tighter histories, less the proposed price. Multiply by the **free parent** pin density, enclosing the product from below on equal strips. Use those constants as $c_i$. Starting at zero, the discounted prefix check above requires
$$
          \sum_{i=1}^k c_i r^{i-1}\ge0,\qquad
          r=\exp(-1.033d),
$$
for every strip endpoint $k$, after cancelling the positive integral over the first strip. [The checker](../sim/cart/gate/witness_price.py) in `height_prefix` takes $0<1.033d\le1$, brackets $r$ by the alternating sums of orders 23 and 24, and rounds the powers outward to multiples of $2^{-96}$. A negative **upper** endpoint rules out this choice of step data. For instance $d=1/2$ and $c=(1,-3,5)$ fail at the second strip even though the last sum is positive.

Where this test survives, compute $v_j$ by (19) when available, retaining at least $l_j$. Enclose $fh_j$ and $h_j/\gamma_j$ from below for (28). A failure for coarse lower inputs alone need not persist with sharper data. To apply the result to a whole tree one still needs the tails, coverage of all locations and a recursion preserving the required credit at the next length. No assertion about those inputs follows from the arithmetic examples.

### Two height tests on the Brownian density

**Computer-assisted.** At lengths $1368/192\le\ell<1369/192$ fix the signed winning location, with shorter fraction $(1+x^2)/4$. For almost every such location with positive density, under any of the incoming upper histories in (1), the conditional mean residual cost has the following lower bounds. The first column of prices uses the uniform continuation on both children. The second adds the differential comparison (27). These are **raw** costs excluding the common noise. No human has read this and there has been no independent AI review.

| Range of $x$ | Without (27) | With (27) |
|---|---:|---:|
| $36/64<x<37/64$ | 2.954733 | 2.954733 |
| $37/64<x<38/64$ | 3.005471 | 3.007644 |

The gain of 0.002173 in the second row comes from the child laws, with identical parent density bounds in both columns. For these step inputs and zero starting credit each price fails at the next millionth. This last statement concerns the certificate only. Before the partial-line improvement the unrestricted calculation averaging all locations in this length cell gives 2.984106. The two tests alone do not raise that bound. The first location box straddles $p=1/3$, so the shorter child gets no new quarter line there.

Use the same [location atoms](#using-the-crossing-inside-a-location-cell) and uniform child table as before. At the free parent the two orientations are symmetric. In (27) use $m=A+T$ with $-129/32\le T\le2$. Both omitted tails cover the cap $4.505166$ by the [tail argument](#charging-for-a-missing-part-of-a-child-law). For a proposed price $w$ through the cap, take the ordinary free atom $F,B,e$, with both ordinary child prices in $e$. Use
$$
       c_i=F(e-w)_+-B(w-e)_+
$$
by the same two cases as (17). Here the density and prices are scaled as in [the location calculation](#length-height-and-location-cells). The factor scaling the density is constant across height. Multiplying $S$ by both scale factors leaves (27) valid with $\gamma_j$ expressed in the price units.

On each arm use (19) at the free-parent pin. Take $h_j$ to be the smallest increase over that arm's ordinary line price among the feasible length cells. These minima are separate, so adding the increases to the minimum ordinary sum remains safe. Put $r$ equal to the lower endpoint of the **opposite** fraction and bound $\gamma_j$ above in millionths by
$$
    \frac{10^6}{12}\left(\frac{1369(1-r)}{192}\right)^3
    \frac{153}{70}\sqrt{\frac{22}{56r}},
$$
rounding the square root upwards. This uses $\pi<22/7$. For the two terms of the minimum use $Fh_j$ and $h_j$ divided by this upper bound as coefficients. For the first column set $h_j=0$. All the inputs are constant within each height strip.

[The rational test](../sim/cart/gate/test_witness_price.py) checks both signs using (28) on [the saved data](../sim/cart/gate/pressure.txt), rounding the two running values outwards to whole units after each step. Use 128 subdivisions per strip for the second row with (27), one otherwise. At each displayed price all lower estimates are nonnegative. At one millionth more an upper estimate is negative. The latter rules out every larger price by comparison since $c_i$ decreases weakly with $w$. See [reproduction](../sim/cart/gate/README.md#two-conditional-height-tests).

## Keeping a line that ends before the search

**Paper.** A line reaching just three quarters of the distance to the first searched point already allows use of the full quarter table. Average its prices with a tilted Gaussian weight. This preserves the old constraint in **both** the current search comparison and the continuation prices. The argument has not had independent AI review. No human has read this.

Use the duration-four coordinates of (14). The actual history implies $Y(u)\le Hu$ for $0\le u\le r$, where $3/4\le r<1$. At the other endpoint suppose a quarter line $K$ is available, allowing $K=\infty$. As always, further upper tests are allowed. Write $V(h,K)$ for a nonincreasing table of raw prices proved by the location calculation (12)–(17), including the option to use weaker lines. Use only prices obtained by that one-generation argument, with valid conditional child prices. The seed itself need not transfer to an artificial mixture component.

Put $\sigma^2=1/r-1$, let $T$ have normal law $N(H,\sigma^2)$, and write
$$
          w_t(y)=(t-y)_+,\qquad D(t)=E w_t(Y(1))
$$
under the **free** duration-four bridge, so $Y(1)\sim N(0,3/4)$. Round $\max(H,T)$ up to a table slope $h(T)$, allowing infinity. Then the actual conditional mean residual cost at this node is at least
$$
               \frac{E[D(T)V(h(T),K)]}{E D(T)}.                  \tag{29}
$$
Neither expectation involves the actual incoming tests.

### Why a slope mixture works

Given $Y(1)=y$, the free value $Y(r)/r$ has law $N(y,1/r-1)$. Put a positive gap $\epsilon$ at the initial pin in the line test. Given $Y(r)$, reflection gives passage probability $1-\exp[-2\epsilon(\epsilon/r+H-Y(r)/r)_+]$. Divide by $2\epsilon$ and pass to the limit. The induced weight on the search interval is
$$
                         E_T w_T(y).
$$
The normalizer is the same as that used for a full quarter line. One may instead move the initial pin down by $\epsilon$, with the same limit. Reflection in this case replaces $\epsilon/r+H$ by $H$ and the intermediate Gaussian mean tends to $y$.

Relative to this search measure the remaining tests multiply by a nonnegative decreasing function $G$ of the search ordinates. Indeed the omitted tests inside the search are upper tests. On each exterior interval the conditional chance of passing extra tests decreases as the adjoining search ordinate increases, by association and the endpoint tilt used for (2). For contacts take the same inward pins and divide by the entrance factors before taking the limit. The resulting factors may be unbounded. Decreasing order passes by the cross-product inequality for the two kernels, and only integrable measures are used. The factor on the opposite side includes $w_K(Y(3))$ if $K$ is finite. Removing that factor from $G$ still leaves a decreasing function there by the same conditional comparison.

For a given $T=t$ the search measure is weighted by $w_t(Y(1))G$. Relative to the two full lines $h(t),K$ this is again a decreasing tilt. In fact $w_t/w_{h(t)}$ decreases on the support of the latter, using weight one at infinity. At each fixed winning location this gives (2) as well. Raising the inner pin and the signed caps increases the search ordinates under the two loose lines by the same association argument as in (2), so the expectation of the remaining decreasing tilt cannot increase. This proves the density order needed for (52) under each component. Consequently the [common denominator comparison](#one-bound-across-all-winning-locations) and the comparison for a negative crossing both hold under this component. For (12), condition first on the signed cap, then on the winning ordinate as in its proof. For the crossing use association inside the two-line box with the winning pin fixed. The extra decreasing endpoint factors can also be written as integrals of indicators of tighter bounds on the search endpoints. This gives the same comparisons by linearity after multiplication by the loose mass. Apply dense monitoring and the pin law as in (12).

There is a qualification concerning descendants. **First** replace their true costs by lower conditional means given the actual signed pin, leaving the local payment as a function of the full search. The resulting lower integrand depends only on the search. One may take a common continuation bound dominating the prices required for all $h\ge H$ in the table. Indeed the outer quarter of the child at this end reaches only to $u=p\le3/4\le r$, where $p$ is that child's fraction. Thus the actual old line implies every transmitted old line used in these comparisons. The same holds at the other end and the new line is determined by the signed pin. Taking the maximum of the valid conditional lower bounds gives such a common bound. Now mix **that integrand** and apply the one-generation argument separately at each $t$. Conditioning the actual descendants on a mixture label could change their laws and is unnecessary.

The slope law after imposing the remaining tests has density proportional to $E[w_t(Y(1))G]$ relative to the original normal law. Its ratio to the law tilted by $D(t)$ is nonincreasing in $t$. Indeed given $Y(1)=y$ the free conditional mean of $G$ is nonincreasing in $y$ by translation of the bridge. The distribution of $y$ weighted by $w_t(y)$ increases with $t$, by the same hinge ratio. Truncation and monotone convergence allow unbounded $G$. The extra tilt therefore increases the expectation of the nonincreasing table price, proving (29).

### Explicit weights

For $t\ge H\ge0$ and $x=(t-H)/\sigma$, the upper tail of the law in (29) is at most
$$
  \bar\Phi(x)+\frac{\sigma\phi(x)}{D(H)}
  \le e^{-x^2/2}\left[\min(1/2,0.4/x)
                   +\frac{0.4\sigma}{\max(H,0.345+H/2)}\right].   \tag{30}
$$
Take the first entry in the minimum at zero. Convexity gives $E D(T)\ge D(H)$ and the Lipschitz bound $D(T)\le D(H)+T-H$ on the upper tail gives the first inequality. Use $D(H)\ge H$ and the tangent at zero, with $D(0)=\sqrt{3/(8\pi)}>0.345$. The two Gaussian estimates follow by shifting the integral to zero and by integration of $u\phi(u)$ on the tail. Start from $V(\infty,K)$ and add each successive price difference times the lower bound on the probability of $T\le t$ at its smaller slope $t\ge H$.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the hinge cross-product, its abstract integral comparison on two ordered pieces, normalization of the tail and summation of the price differences in `WallStep.partial_hinge`, `WallStep.partial_tail`, `WallStep.partial_normalize` and `WallStep.partial_price`. The disintegration, stochastic comparisons and numerical inputs remain outside Lean.


### Applying the short line at an actual cut

**Computer-assisted.** In [the first height test](#two-height-tests-on-the-brownian-density), changing just the new short-arm continuation by (29) raises the conditional bound from 2.954733 to **3.003097**. With the same inputs the test at the next millionth fails. This is still a conditional cost on one location box. Using (29) recursively in [the location table](#averaging-the-two-line-prices) with [curvature](#carrying-curvature-to-a-smaller-interval) and the [stronger starting price](#length-height-and-location-cells) gives 3.327023 for the whole length cell 1368, averaged over winning locations under arbitrary earlier tests. These computations await independent AI review. No human has read this.

For a shorter fraction box with $4/13\le p_-<1/3$ the child inherits the line up to $r=4-1/p_-\ge3/4$. Indeed the parent search covers inward fractions through $1-1/(4p)$ of that child. Apply the [same slope upper bound](#length-height-and-location-cells) on this shorter domain, raising it to zero if negative. For the negative noise case of the older bound use
$$
     \sqrt{1-p}+\sqrt{1-p+x/(1-x)}\le\sqrt{3/4}+\sqrt{3/4+1/3}<2
$$
for $0\le x\le1/4$. Thus the coefficient of $z$ in the slope formula is at least $1/4$ even below one third. The eight-interval calculation can bound the analytic expression on the whole quarter even though the test is only imposed through $r$.

The shorter child uses (29) with its received remote slope as $K$. For a length below 1.5 the table is constant in both slopes and we simply use the old uniform price. From 1.5 on check that the calculated price, allowing weaker lines, strictly beats the input seed. This ensures that each component has a one-generation proof as required in (29). Minimize over feasible length pairs after applying the mixture. In the full-mass calculation take the better of this and the increase from (19) on the original line states, comparing complete sums before the crossing test. No such mixture is used in the extension above 12.

Use (30) with $10^{-8}$ added to the computed upper slope before the zero cutoff and to the standard deviation. Here $p_-$ is dyadic, and $1/r-1$ is between 0.03 and 0.34 on the boxes used. Divide the first tail estimate by $\max(x,1/2)$ when forming the $0.4/x$ term, which has no effect inside the minimum. With $0\le H\le t\le2$, $x<12$ and $\max(H,0.345+H/2)\ge0.345$, the same absolute elementary rounding allowance of $10^{-9}$ suffices. The exponential has absolute error at most $10^{-10}$ by the earlier estimates. Subtract $10^{-8}$ from the probability lower bound, round down to millionths and clip below at zero. The price differences telescope, so multiplying by these integer weights and summing fits a signed 64-bit integer.

In [pressure mode](../sim/cart/gate/README.md#two-conditional-height-tests) retain the old table and compute a ninth column with (29) **only** at the final parent. In the affected box the extra short-arm term from (19) was zero. In the other box the price does not change. Keep all the other columns fixed in the rational check. This isolates the change at a single generation.


## A slope mixture for curved constraints

**Paper.** The mixture in (29) has an extension that remembers more than one line. For instance, suppose the history implies a line of slope $a$ up to $r$, then one of slope $b\ge a$ up to the first search point, with $r\ge3/4$. Keep the formula (29), replacing $H$ by $a$ and $T$ by the value after time $1/r-1$ of Brownian motion started at $a$ and **stopped on hitting $b$**. In particular $T\le b$. This choice combines the advantage of the smaller slope near the endpoint with the unconditional limit on how weak the line can become. This argument has not had independent AI review. No human has read this.

### The dual transition

In the exterior unit interval conditional on $Y(1)=y$, write $s=1/u-1$. Then $Y(u)/u=y+W(s)$ for standard Brownian motion $W$, by the covariance. The two slopes give constant ceilings in these coordinates. Starting at the search edge, run below $b$ for time $d=1/r-1$ and assign terminal weight $w_a$ for the remaining line at the contact. This last weight follows from reflection on the original interval $[0,r]$, as for (29). Conditioning on that interval's far value does not change the law of the rest of the path. In the entrance limit the initial inward slack has vanished on $[r,1]$.

Write $K_d^b$ for the transition density killed at $b$, extended by zero for a starting value at or above $b$, and $Q_d^b$ for the transition probability stopped there. For $a\le b$,
$$
        \int_{z<b} K_d^b(y,z)w_a(z)\,dz
               = \int_{t\le b} w_t(y)\,Q_d^b(a,dt).             \tag{31}
$$
For $y\ge b$ both sides vanish. For $y<b$ use $K_d^b(y,z)=\phi_d(y-z)-\phi_d(y+z-2b)$ with $\phi_d$ the centered normal density of variance $d$. The left side is the expectation of
$$
          (X-y)_+-(X-2b+y)_+,\qquad X\sim N(a,d).
$$
Indeed extend $w_a$ by zero for $z\ge b$ and use normal symmetry in the two terms. For $X\le b$ the difference is $w_X(y)$. For $X>b$ it equals $2(b-y)-w_{2b-X}(y)$. Thus the positive contribution uses the free density below $b$ and the atom of mass $2\Pr(X>b)$ at $b$. Subtracting the reflected density gives exactly the right side by reflection of Brownian motion from $a$. This includes $a=b$. Dropping the outer ceiling gives the Gaussian case.

For several consecutive intervals in $u$ ending at $0<r_1<\cdots<r_n=1$, take nondecreasing upper slopes $a_1,\ldots,a_n$. Start the slope at $a_1$. Run successive stopped transitions, with durations $1/r_{i-1}-1/r_i$ and ceilings $a_i$, $i=2,\ldots,n$. Restart at the preceding value after each interval, even after a hit. The expectation of $w_T(y)$ at the resulting slope $T$ gives the exact weight at the search edge. Indeed (31) applies at each stage by conditioning on the current slope, which never exceeds the next ceiling. For the transmitted old constraint use the largest slope needed through $u=3/4$ in place of $H$ in $h(T)$. A curved test can use the running maximum of upper bounds for $Y(u)/u$ on the intervals. This is a relaxation to which the proof of (29) applies. There is no need to assume the true ratio increases.

### A bound without an additional integration

For the two-line case take $a\ge0$ and $a\le t<b$. Put $x=(t-a)/\sqrt d$, $c=(b-a)/\sqrt d$ and $y=2c-x$. In the stopped law the tail probability is $\bar\Phi(x)+\bar\Phi(y)$. The mean of $(T-a)/\sqrt d$ on that tail **before** normalization is
$$
          \phi(x)-\phi(y)+2c\bar\Phi(y)\le\phi(x)+\phi(y).
$$
Both identities follow from the reflected density and the atom above, and the bound uses $c\le y$ and $y\bar\Phi(y)\le\phi(y)$. The stopped mean is $a$. Therefore the tilted upper tail in (29) is bounded by the **sum** of the two expressions on the right of (30), one at $x$ and one at $y$, with $H=a$ and $\sigma=\sqrt d$. For $t\ge b$ the upper tail is zero. This gives a single price at least as high as rounding $b$ up directly. More than one entrance slope is useful only if some price difference is present in the intervening range.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) proves the reflected hinge identity and the first moment estimate from the Mills bound in `WallStep.stopped_hinge` and `WallStep.stopped_moment`. The transition laws and the mixture argument are on paper.

## Carrying curvature to a smaller interval

**Paper.** One can strengthen the information passed through the location table without changing a single Brownian mass integral. The old endpoint moves closer to the new search in units of the parent's length. A line bounding the noise near that endpoint can then be tightened. This argument has not had independent AI review. No human has read this.

Write $A=A_\ell=\ell^{3/2}/4$ and $k_\ell=0$ through length four, $1/2$ above four. A finite stored slope $h$ now requires the following ceiling at the corresponding endpoint in duration-four coordinates.
$$
             Y(u)/u\le h-k_\ell A(1-u)/4,\qquad 0<u\le1.          \tag{32}
$$
This implies the reference line $h$ used on the search. Keep that line in (12)–(17) and in the upper integral in (19). All continuation prices at a pin are for the true history, which has the additional information in (32). In particular (19) still compares the true mass with the mass for a straight line. The hypotheses for its lower price now include (32).

Take an arm with length fraction $p$, length $s=p\ell$ and signed noise $z$ at the parent winner. At the continuing endpoint, the child's ratio is the old ratio at $pu$ times $\sqrt p$, less $z\sqrt{1-p}/2$. As $k_s\le k_\ell$, the new slope in (32) can be taken to be
$$
       \sqrt p\,h-z\sqrt{1-p}/2-k_\ell A\sqrt p(1-p)/4.
$$
The last term is the gain from carrying curvature. It is available even when the child goes back to a straight line.

At the new endpoint use the [same eight subintervals](#length-height-and-location-cells), adding $k_s(1/4-x)$ to the coefficient of $A_s$ in the ratio bound. This affine correction preserves the second derivative estimate. The alternate bound (1) of [the range calculation](cart-ranges.md#1-a-signed-bound-on-either-child) still works. Indeed put $r=\sqrt{1-p}$ and $v=\sqrt{1-p+x/(1-x)}$. Then
$$
 \frac{r}{p(r+v)}
 =\frac1{2p}-\frac{x}{2p(1-x)(r+v)^2}
 \le\frac1{2p}-\frac x2 ,\qquad
 \frac{r}{p(r+v)}-1+x+k_s(1/4-x)\le\frac1{2p}-\frac78.          \tag{33}
$$
For the first inequality $\sqrt{p(1-x)}(r+v)$ is the dot product of the unit vectors $(\sqrt{p(1-x)},\sqrt{1-p+px})$ and $(r,\sqrt p)$. The last inequality uses $x\le1/4$. The coefficient of the noise is unchanged.

A [partial line](#applying-the-short-line-at-an-actual-cut) from this calculation satisfies (32) through its actual reach $r_0\ge3/4$ with slope $H$. Use just the line of slope $H$ to obtain the mixture. Every rounded slope $h(T)\ge H$ satisfies the stronger transmission requirement on the true path since the grandchild needs the bound only up to $u=3/4$. As in (29), replace the child costs by the corresponding conditional lower bounds **before** applying the mixture. The new endpoint of the grandchild uses the usual parent comparison. No artificial mixture path is required to satisfy (32).

In [the program](../sim/cart/gate/location.cpp) choose the larger possible $k_s$ in the new endpoint computation and the smaller possible $k_\ell$ for the subtracted term at the old endpoint. Use the threshold $A=2$ with an outward allowance of $10^{-8}$, and bound $\sqrt p(1-p)$ below by $\sqrt{p_-}(1-p_+)$. A missed subtraction when the interval touches the threshold only weakens a price. The extra products use numbers of magnitude at most 54, so the slope rounding allowance still covers absolute error below $10^{-9}$. In the separate pressure tests set every $k$ to zero to keep the same reference experiment.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the transmission algebra given the coefficient order, the dot product estimate for unit vectors and the last step in (33) in `WallStep.curved_remote`, `WallStep.curved_denominator` and `WallStep.curved_intercept`. The probability comparisons and the numerical enclosures are separate.

## What a missing winner costs in expected area

**Paper.** There is a way to carry the effect of a restriction down the tree even when the surviving mass in (R) is zero in the reference normalization. It uses a difference of **conditional means**. A single formula splits this difference into two nonnegative terms. The first travels into the children. The second pays for changes to the distribution of the current winner. Both terms vanish at a fresh root with the free reference. In particular a high-price winner cannot be removed at will in every generation. The calculation gives a test for retaining an entire average instead of only its cheaper part. It has not had independent AI review. No human has read this.

### A decomposition with two nonnegative terms

Use the [pin law](#the-measure-at-the-winning-cut) and two upper histories $U\le V$ as in (12). Normalize each to probability separately. Take a bounded increasing continuous path functional $H$, using pointwise order of the noise bridge. The signed chord area $H=\mathcal A=\int_I(W-P_I W)$ and the exponential of a positive multiple of this area are also allowed. Write
$$
 r_V(t)=E_V[H\mid M\le t],\qquad s_V(x,t)=E_V[H\mid X=x,M=t].
$$
Put $r_V=r_V(+\infty)$ and use the corresponding notation under $U$. Suppress $dx\,dt$ inside integrals over the pin. With $f$ denoting probability densities and $F$ their cumulative masses in height, put
$$
 \delta(x,t)=\frac{F_U(t)}{F_V(t)}f_V(x,t)-f_U(x,t).
$$
Then
$$
 \begin{aligned}
 F_U(b)(r_V(b)-r_U(b))
 &=\int_{t\le b} f_U(s_V-s_U)
   +\int_{t\le b}\delta\,(s_V-r_V(t)).                         \tag{34}
 \end{aligned}
$$
In particular the identity holds at $b=+\infty$. Each integrand is nonnegative almost everywhere. Only the conditionally normalized pin laws occur, with no requirement to match the endpoint contact types.

Indeed $F_V(t)>0$ at each finite height by support, using slack on the search and the outer contact collars. By (12) and differentiation, $\delta\ge0$ almost everywhere. One may first differentiate on a countable algebra of location sets and then extend to all Borel sets. The pin law under $U$ is stochastically below the one under $V$ **at the same pin** on each side, by association with the additional upper tests. Thus $s_U\le s_V$ at pins used under $U$. Under $V$ with $M\le t$, raising the ordinate at $x$ to $C_t(x)$ increases the path in stochastic order whenever the pin is feasible. To see this, use ordinary bridges conditioned at that ordinate and impose all the fixed ceilings, including $C_t$. The two conditioned segments are independent. On a finite grid the endpoint tilt on each segment is increasing in the neighboring ordinate. Association gives the order. Take dense grids and then take the pin gap to zero as in (1). The resulting law is exactly the product law at the winning pin. Thus $r_V(t)\le s_V(x,t)$ for $f_V$-almost every pin. Thresholding at $t$ is essential for this last comparison.

For bounded $H$ the functions $F_Vr_V,F_Ur_U$ are absolutely continuous and their derivatives are the location integrals of $f_Vs_V,f_Us_U$. Differentiate $F_U(r_V-r_U)$ on compact intervals, using the quotient rule for $r_V$. This gives the two terms in (34). The lower boundary vanishes since $F_U(-\infty)=0$. For the area use clipping to $[-n,n]$ and for its exponential use truncation from above. Differences of expectations in stochastic order increase to the untruncated differences because the successive increments of the truncated functions are increasing functions. Apply monotone convergence on the right. The first moments exist under all the laws used here. At positive times away from contact collars the ordinary free bridge bounds suffice after integrating out the collars. On a contact collar use the radial three-dimensional bridge representation in (1) and its exponential bound linear in the finishing gap and the bridge supremum. These have Gaussian tails after integration against the transition density. This gives all exponential moments of the path supremum at fixed parameters, including at feasible pins.

### A price using the difference

Let $D$ be a nonnegative score and $\lambda\ge0$. Suppose the pin price $d(x,t)$ satisfies
$$
       d\le E_U[D\mid X=x,M=t]+\lambda(s_V-s_U)
$$
for every history to be priced. We want a lower bound on $E_U[D\mid M\le b]+\lambda(r_V(b)-r_U(b))$. On any finite height interval where a locally absolutely continuous function $v$ starts below this quantity, it stays below it if
$$
 v'(t)\le \int \frac{f_V(x,t)}{F_V(t)}
       \min\{d(x,t)-v(t),\ \lambda(s_V(x,t)-r_V(t))\}\,dx.      \tag{35}
$$
Multiply by $F_U$, add $F_U'v$ and compare with the derivative in (34) plus the derivative of the truncated score integral. The two weights on the right of (34) add to $(F_U/F_V)f_V$. This proves (35), assuming the stated integrals exist. One can start at $-\infty$ with bounded $v$ by letting the initial height decrease without bound in the integrated inequality.

As a special case suppose $d$ is bounded. Let $v(t)$ be its **whole** mean under $V$ through height $t$. This works if $d-v(t)\le\lambda(s_V-r_V(t))$ almost everywhere. The right side of (35) is then exactly the derivative of the mean. The case $\lambda=0$ gives the adverse part alone. This explains when the extra information recovers all the positive contributions to an average.

There is a direct finite version. Given a previous price $v$ at height $a$, one may use $w$ at $b>a$ if
$$
 F_V(a)(v-w)+\int_{a<t\le b} f_V
        \min\{d-w,\ \lambda(s_V-r_V(b))\}\ge0.                 \tag{36}
$$
Here the second term in the minimum **can be negative**. For the proof set $\theta=F_U(a)/F_V(a)$. The change in the left side of (34) across the band equals
$$
 \int_{a<t\le b}\left[f_U(s_V-s_U)
                   +(\theta f_V-f_U)(s_V-r_V(b))\right].
$$
Expand the two integrals, using $F_U(a)=\theta F_V(a)$. The coefficient $\theta f_V-f_U$ is nonnegative by (12). Multiplying (36) by $\theta$ gives the claim by the same minimum argument. One cannot replace $r_V(b)$ by $r_V(a)$ in this calculation.

### Using only scalar lower bounds

For signed area one need not compute the expectation of the statistic at every pin. Work directly with prices for $E_U[D-\lambda\mathcal A]$ at several nonnegative $\lambda$. For residual CART cost take the usual signed continuation on the two arms. Conditional on a pin, let $q$ bound the mean local payment from below, and $P_j(\lambda)$ bound the mean of the corresponding cost minus $\lambda\mathcal A_j$ under the true conditional law on arm $j$. A valid integrand for the price at the parent is
$$
           q-\lambda\sqrt G\,z+P_L(\lambda)+P_R(\lambda).        \tag{37}
$$
This follows from the [triangle identity](#transfer-credit-between-generations). At an actual negative win the signed-tree inequality is applied to cost first. The area is then subtracted on both sides and split at the **signed** pin. There is no conditioning of the child laws on the negative test. For a terminal charge the area still belongs in the price. In particular a constant terminal cost is a lower price for every $\lambda$ since $E_U\mathcal A\le0$.

Apply (13) with these signed prices. Equivalently, substitute $d=$ (37) $+\lambda s_V$ into (36) and subtract $\lambda r_V$ at the appropriate edge from each of the two band prices. The $s_V$ terms integrate exactly to the change of $F_V r_V$ and cancel. At any band edge, if $B(\beta)$ is valid at $0\le\beta\le\lambda$ and $a\ge E_U[\mathcal A\mid M\le t]$, then
$$
              B(\lambda)\ge B(\beta)-(\lambda-\beta)a            \tag{38}
$$
is available as an additional lower bound, meaning one may raise the stored $B(\lambda)$ to the right side. The same rule holds in each child after the pin with its own upper estimate on area. This step uses the true mean only in a one-sided inequality.

Here are two explicit choices. Write $S=\ell^{3/2}/4$ and take standard normal density and distribution $\phi,\Phi$.

* For a parent cap $M\le t$ take $a=-S\phi(t-S)/\Phi(t-S)$. Retain only the test at the midpoint. Its standardized ordinate has covariance $S$ with area by integrating the two linear pieces of the bridge covariance. The other tests lower mean area by association.
* On a child of length $s$ in duration-four coordinates, suppose the history implies $Y(u)\le h u$ through $0<r<4$. Let $\sigma^2=1/r-1/4$ and $D=E(h-\sigma N)_+$ with $N$ standard normal. One may take
  $$
         a=-\frac{s^{3/2}}4(1-r/4)\,\Phi(h/\sigma)/D .           \tag{39}
  $$
  Under just this contact line the search is irrelevant. Reflection tilts the free law of $Y(r)/r$ by the hinge $(h-Y(r)/r)_+$. Gaussian integration by parts gives $E Y(r)=-(1-r/4)\Phi(h/\sigma)/D$. Between the three ordinates at $0,r,4$ the conditional mean is at most linear interpolation, by the upper test on the first part and ordinary bridging on the second. Integrate the two chords and multiply by $s^{3/2}/8$ to return to physical area. Additional restrictions decrease the mean. This bound also applies to lines ending before $3/4$.

For (37) at a fresh root one may take the best price over all $\lambda$, since mean area is zero. On a selected interval $E_U\mathcal A$ need not vanish. An upper estimate on it alone does **not** justify restoring the price there. For example, a proof using the [terminal contact test](cart-gate.md) needs an allowance for the negative mean at the terminal constraint or the price at zero. Nor can one use the previous constant right-tail bound unchanged for $\lambda>0$, because of the unbounded term in (37).

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the derivative splitting and the two signs given density and mean order in `WallStep.gap_split`, the minimum argument in `WallStep.gap_price`, the finite cancellation in `WallStep.gap_band` and the scalar implications for (37) and (38) in `WallStep.gap_transfer` and `WallStep.gap_lift`. The orders, disintegration and integrations here are on paper.

## Exact mean area at an endpoint line

**Paper.** For a line of slope **zero** through duration $r$, the negative expected area in (39) is exactly $(s^{3/2}/4)\sqrt{\pi r/2}$ when there are no other restrictions. The chord estimate in (39) gives this number times $\sqrt{1-r/4}$. The improvement can be used at both endpoints of a cell. There is also a one-dimensional formula for any slope, including negative slopes. The proof has not had independent AI review. No human has read this.

### The formula

Work on a block of physical length $s$, with $S=s^{3/2}/4$, duration-four bridge $Y$ and the single contact line $Y(t)\le h t$ on $[0,r]$, $0<r<4$. Write
$$
 v=1-r/4,\qquad u=h\sqrt r,\qquad
 m(w)=\frac{\bar\Phi(w)}{\phi(w)}
     =\int_0^\infty e^{-wz-z^2/2}\,dz.
$$
Let $X\sim N(u,v)$, $D=E X_+$ and give $W$ the probability law obtained by weighting $X$ by $X_+/D$. Define
$$
 y=\sqrt r\, v\Phi(u/\sqrt v)/D,\qquad
 e=\frac{r^{3/2}}4 E m(W).
$$
Then
$$
            -E Y(r)=y,\qquad -E\mathcal A=S(y+e).                \tag{40}
$$
For a lower bound on $e$, $E m(W)\ge m(E W)$ with $E W=u+y/\sqrt r$. One can further bound $m(w)\ge2/(w+\sqrt{w^2+4})$ for $w\ge0$. Indeed the square of its integral representation is at least $\int_0^\infty z e^{-wz-z^2/2}dz=1-wm(w)$, by grouping the two integration variables by their sum. For an upper bound use $m(0)=\sqrt{\pi/2}$. For $h\ge0$ one can use the smaller $m(0)/(1+\sqrt v)$, and for $h\le0$ the latter is another lower bound. This follows from the zero-slope calculation below and the exponential tilt of $W$ in $u$.

### Radial bridge integral

Reflection gives $(hr-Y(r))/\sqrt r$ the law of $W$. Ordinary Gaussian integration by parts gives the formulas for $y$ and $E W$. Given $W=w$ the gap below the line on the first part, scaled to unit time and divided by $\sqrt r$, is a three-dimensional radial bridge $R$ from 0 to $w$. This is the straight-wall case of the [contact representation](cart-contact.md#3-deriving-the-entrance-weight). We claim
$$
                   E\int_0^1(R_a-aw)\,da=\tfrac12 m(w).
$$
For $w>0$, take a three-dimensional Brownian motion $B$ starting at zero and a fixed vector $b$ of length $w$. The marginal at time $a$ is $a|b+B_{(1-a)/a}|$. The derivative of $E|b+B_t|$ is $E|b+B_t|^{-1}$ by the heat equation and $\Delta |x|=2/|x|$. Integration by parts on the complement of a ball of radius $\epsilon$ has vanishing boundary terms as $\epsilon\downarrow0$. By spherical integration the derivative equals $(2\Phi(w/\sqrt t)-1)/w$. Indeed the spherical average of the reciprocal distance for a sphere of radius $z$ is $1/\max(w,z)$ by integrating over the polar cosine. Integrating this against $\sqrt{2/\pi}\,z^2 t^{-3/2}e^{-z^2/(2t)}$ gives the displayed derivative.

Integrate the derivative from 0 to $(1-a)/a$ and interchange nonnegative integrals. Substituting $x=w/\sqrt t$ and integrating by parts gives
$$
 \frac1{2w}\int_0^\infty\frac{2\Phi(w/\sqrt t)-1}{(1+t)^2}dt
      = w\int_0^\infty\frac{\phi(x)}{x^2+w^2}dx
      =\tfrac12 m(w).
$$
For the last equality use $w/(x^2+w^2)=\int_0^\infty e^{-wz}\cos(xz)dz$ and the normal characteristic function. The interchange is absolutely integrable for $w>0$. Continuity at zero follows by translating a common vector bridge and using the triangle inequality. The mean path on the remaining interval $[r,4]$ is linear. Integrate the two chords, add this radial excess and multiply by $S/2$ to obtain (40).

At $h=0$, $W$ has density $w e^{-w^2/(2v)}/v$ on the positive half-line. Integrating by parts with $m'(w)=w m(w)-1$ gives
$$
              E m(W)=m(0)+v E m(W)-\sqrt v\,m(0).
$$
Thus $E m(W)=m(0)/(1+\sqrt v)$. Also $y=\sqrt{rv}\,m(0)$, and $y+e=\sqrt r\,m(0)$ as claimed.

### Both ends and the reverse estimate

Suppose two lines hold from opposite ends over disjoint interiors of lengths $r_1,r_2$ in duration-four time. Allow arbitrary further upper restrictions. With $v_i,y_i,e_i$ from (40),
$$
     -E\mathcal A/S\ \ge\ \max\{y_1+e_1,\ y_2+e_2,
                          \ v_2 y_1+v_1 y_2+e_1+e_2\}.          \tag{41}
$$
Each endpoint interval has expected path at most the one under its own line. On the intervening interval condition on its two values. The mean path is at most their chord by association under the remaining upper restrictions. Thus one may use the two separate radial excesses and integrate the polygon with values $0,-y_1,-y_2,0$ at times $0,r_1,4-r_2,4$. This gives the last term. Apply (40) to one line at a time for the others. The same reasoning works if the intervals just meet, using the respective bounds separately at the common point.

In the **other direction**, take a signed arm in a fresh parent at an interior winning fraction $p$ and height $m$. Put $q=1-p$, $R=1-1/(4p)$, $s=p\ell$ and $S=s^{3/2}/4$. The exact new ceiling for $Y(4x)/(4x)$ on $0<x\le R$ is
$$
 H(x)=\frac{m}{2(\sqrt q+\sqrt{q+x/(1-x)})}-S(1-x).
$$
Set $B=\min\{4q,(\sqrt q+\sqrt{3p})^2/(4p)\}$. A lower line through the **entire** contact has slope
$$
          h=H(0)-R\left(\frac{m_+}{4\sqrt q\,B}-S\right)_+.      \tag{42}
$$
Indeed the square $B(x)=(\sqrt{q(1-x)}+\sqrt{q+px})^2$ is concave by the concavity of the geometric mean, with minimum $B$ on this interval. Rationalization gives $H(x)=H(0)+x(S-m/(4\sqrt q B(x)))$. Hence $H(x)\ge h$. By association the negative expected area at the true pin is at most $S(y+e)$ evaluated at $(h,4R)$. No incoming test other than the new ceiling is allowed for this conclusion unless it too is implied by the lower line. In particular, an arm price $P(\lambda)$ as in (37) now gives the ordinary lower price $P(\lambda)-\lambda S(y+e)$ at this pin. In a general selected parent (41) still works, but (42) need not bound the negative area from above.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the scalar zero-slope reduction, the two-chord addition and the lower-line inequality in `WallStep.radial_zero`, `WallStep.area_two` and `WallStep.area_reverse`, assuming the radial integration formula, the individual bounds and the coefficient estimate respectively. The Brownian calculations are on paper.

## Area from the cumulative mass table

**Paper.** The same cumulative probabilities used in (16) give a lower bound on negative mean area under a signed cap. This avoids integrating a separate area statistic against every pin density. Use the bound for (38). There is also a finite allowance for restoring the infinite right tail after pricing (37) through height $A+2$. Neither calculation has had independent AI review. No human has read this.

### Changing the drift

Use duration-four time, $h(u)=\sqrt{u(1-u/4)}$, and let $F(m,A,H,K)$ be the **raw** mass
$$
 E\big[1_{\{Y\le mh-Ah^2\text{ on }[1,3]\}}
                (H-Y(1))_+(K-Y(3))_+\big].
$$
Omit a factor for an unrestricted endpoint. Take the capped law with those straight endpoint lines and no further restrictions. Define
$$
 X=\tfrac12\int_1^3 Y(u)\,du+\tfrac14(Y(1)+Y(3)),\qquad C=-E_{\rm cap}X .
$$
This is the negative mean of $\mathcal A/A$ with the exterior intervals replaced by their chords. Write $B_i$ for each finite slope and $W_i$ for its gap at time 1 or 3. With $m_0$ denoting the Mills ratio $m(\cdot)$ in (40),
$$
 \begin{aligned}
 C&=\left.\frac d{dt}\log F(m,A-t,H+3t/4,K+3t/4)\right|_{t=0},\\
 -E_{\rm cap}\mathcal A/A&=C+\tfrac14\sum_i E_{\rm cap}m_0(W_i).
 \end{aligned}                                                    \tag{43}
$$
Indeed under the free bridge $\operatorname{Cov}(X,Y(u))=h(u)^2$ on the search. One can replace the two exterior intervals by their conditional means in this covariance. Gaussian translation by $-t h^2$ on the search therefore identifies the shifted mass divided by the original mass with $E_{\rm cap}\exp(-tX-t^2\operatorname{Var}_{\rm free}(X)/2)$, where the free variance is $31/24$. This proves the derivative. Given the search, each restricted exterior interval contributes the radial excess in (40), and each free one has mean equal to its chord. Under arbitrary further upper tests the second line of (43) gives a **lower** bound on negative mean area by association.

Here are two ways of using secants. The logarithm in (43) is concave in $t$ by Gaussian log concavity with the two hinge factors, first at finitely many sites and then by a dense limit. Thus forward and backward secants bracket $C$. Alternatively, without changing $A$, one can take the following lower bound for $C$ with any positive steps $b,b_i$,
$$
 c=\frac{\sqrt{3/4}}{b}\log\frac{F(m+b,A,H,K)}{F}
       +\frac34\sum_i\frac{F-F(B_i-b_i)}{b_i F}.
$$
In the last expression change only the indicated slope. Indeed $h^2\ge\sqrt{3/4}\,h$ on the search, so for $t>0$ increasing $m$ by $t\sqrt{3/4}$ is a smaller relaxation than decreasing $A$ by $t$. Use concavity of $\log F$ in $m$ and convexity of each hinge in its slope. The slope derivatives are continuous in these variables by dominated convergence, since both endpoint ordinates and the signed maximum have no atoms. This justifies adding the separate slope derivatives to the right derivative in height. Take any smaller estimates for the individual terms, including zero.

With $n=1$ or $2$ finite slopes and $g=\sum_i B_i$, the same $c$ gives
$$
       -E_{\rm cap}\mathcal A/A
       \ge c+\frac n4 m_0\left(\max\{0,(g+4c/3)/n\}\right).       \tag{44}
$$
Indeed both endpoint means are nonpositive by association. Between them the mean path is at most their chord, giving $C\ge3s/4$ for $s$ the sum of the negatives of the means at the restricted ends. Apply Jensen's inequality to the gaps in (43), of average mean $(g+s)/n$. The Mills ratio is decreasing with derivative at least $-1$ on the positive half-line. Substituting the argument in (44) can overstate the radial term by at most $(C-c)/3$, covered by the chord surplus. This bound uses the actual line law before any comparison with additional tests.

### Restoring the right tail

Write $T=M-A$, $k=\lambda A>0$. Suppose (37) has lower conditional mean $v$ through $T=2$, and $P_L,P_R$ are lower prices at this coefficient on the two children for $T>2$, uniform in that tail for each fraction $p$. With $h=2\sqrt{p(1-p)}$, $G=A^2h^2$ put
$$
 \begin{aligned}
 r&=\inf_p\{P_L+P_R+\min(4-2k-(k/2-2)_+^2,\ G-k(2+A(1-h)))\},\\
 x&=2+(r-v)_+/k .
 \end{aligned}
$$
Then the **uncapped** lower price is at least
$$
          v-e^{-3x^2/8}\big((v-r)_++4k/(3x)\big).                \tag{45}
$$
Indeed on the tail the local payment is at least $\min(z^2,G)$ since $M>\tau$, and $z=T+A(1-h)\ge2$. Minimize $z^2-kz$ on $[2,\infty)$ and use $G-kz$ for the other term. Thus the tail price is at least $r-k(T-2)$. Its expected shortfall from $v$ on the tail is bounded by
$$
          (v-r)_+\Pr(T>2)+k\int_x^\infty\Pr(T>u)\,du .
$$
For $u\ge2$, $T>u$ requires $\max Y>\sqrt{3/4}\,u$. Association and free bridge reflection bound its probability under any incoming upper restrictions by $\exp(-3u^2/8)$. Integrate using $1\le u/x$ and note that $x=2$ whenever $v>r$. This proves (45) with no conditioning of either child on the negative test.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks absorption of a Lipschitz error for two endpoints in `WallStep.chord_excess` and the local quadratic and minimum in `WallStep.chord_tail_square` and `WallStep.chord_tail_min`. These use the mean and coefficient inequalities above. The area identities, probability bounds and integral are on paper.

## Using the full stopping cost

**Paper.** At an expensive signed winner, keeping all of the child credit can give away part of the stopping cost. The chord below uses a coefficient between zero and one on the children. The coefficient is fixed at the winning pin, before any mixture of reference slopes. This gives an improvement on both outcomes of (15) without requiring a child mean conditional on the negative test. No human has read this and it has not had independent AI review.

### At one signed pin

Write $B=4A^2/3$ for the bias at the parent, $C=B-G$ for the sum of child biases and $V$ for the sum of the actual optimally pruned residual costs of the two signed children. Thus $0\le V\le C$. Use $m$ for the signed winning height, $v$ for the negative peak, $n=z^2$ and $a=\sqrt{3/4}\,A$. Set
$$
 s=\min(B,(a+|m|)^2),\quad r=\min(s,n),\qquad
 t=\frac{\min(s,n+C)-r}{C}=\min(1,(s-n)_+/C).
$$
Here $C>0$. A crossing means $v>\max(m,\tau)$. A miss is its complement. The parent residual cost is bounded below by
$$
      tV+
       \begin{cases}
          B-tC &\text{on a crossing},\\
          r    &\text{on a miss}.
       \end{cases}                                               \tag{46}
$$
Indeed on a crossing the true CART split costs at least $(a+v)^2\ge B$, even before the children. On any negative win $v\ge |m|$ so the cost is at least $s$. On agreement it is $\min(B,n+V)$. Thus on a miss one can use $\min(s,n+V)$, a concave function of $V$ with chord $r+tV$. The term $tV$ is present on both outcomes, so for the mean at a pin one may replace $V$ by a lower mean $k$ given just that pin and the incoming tests. In particular each child uses the upper tests only.

The two resulting prices dominate $G+k$ and $d+k$ respectively for $d\le\min(n,s-C)$, which includes the earlier local floor. For the miss use $r+tC\ge d+C$ and $t\le1$. For the crossing subtract $(1-t)(C-k)$ from the improvement to get zero. The chord also maximizes the price on a miss at each $k\in[0,C]$ among affine minorants on this interval. This last assertion is only about the miss, since assigning no child credit can give more on a crossing.

One may use (46) inside (29). First take the true lower mean $k$ on the two arms using only the available history and pin. Both $t$ and the two terms after $tV$ are common to every mixture component. Replace $V$ in the integral by $k$ before mixing. One may now weaken $k$ separately under each component. In contrast, optimizing a coefficient separately for each component **before** replacing $V$ would require control of the joint law of $V$ and the negative test under those components.

### Enclosing the two prices on a box

Take $B_-\le B$, $C_+\ge C$, $n_-\le n$, $s_-\le s$ and $w_+\ge(a+|m|)^2$, all nonnegative. Write $[x]_0^1=\min(1,\max(0,x))$. With a common $0\le k\le C$ the following are lower estimates for the two prices in (46) including the child terms,
$$
 \begin{aligned}
    P&= B_- - u(C_+-k),
       &u&=[(\min(B_-,w_+)-n_-)/C_+]_0^1,\\
    Q&= \min(s_-,n_-)+j k,
       &j&=[(s_--n_-)/C_+]_0^1 .
 \end{aligned}                                                    \tag{47}
$$
For $P$ use $tC\le uC_++B-B_-$, since the two minima and the positive part change by at most the increase of $B_-$. If $t\ge u$, subtract $tk$ on the left and $uk$ on the right. If $t<u$ use $t(C-k)\le u(C_+-k)$ directly. For $Q$ the lower chord is below $\min(s,n+V)$ at both $0$ and $C$ and therefore below its chord on that interval.

One may raise $P$ to the previous lower bound on $G+k$, and decrease $Q$ to $\min(P,Q)$. With these choices (15) and the ratio improvement apply at the **same atom mass**. Use the better of the previous rounded atom price and the new one at that mass. To see this, the true conditional floor is always the one in (46) with the true crossing and miss probabilities. Each pair gives a lower estimate on the same two terms, so the true surplus dominates both atom inequalities at every proposed price below the crossing floor. In (17) the larger price still has its required conditional interpretation. On infeasible pins there is no child estimate to improve.

**Computer-assisted.** The location calculation uses $\epsilon=10^{-8}$ and
$$
\begin{aligned}
 B_-&=4A_-^2/3-\epsilon,\qquad C_+=4A_+^2/3-g+\epsilon,\\
 n_-&=(\operatorname{dist}(0,[z])^2-\epsilon)_+,\\
 s_-&=\min(B_-,(\sqrt{3/4}\,A_-+\operatorname{dist}(0,[m]))^2-\epsilon),\\
 w_+&=(\sqrt{3/4}\,A_++\max_{m\in[m]}|m|)^2+\epsilon .
\end{aligned}
$$
Here $[m]=[A_-+T_-,A_++T_+]$, $[z]$ is the pin noise interval and $g$ is the padded lower gain. Use $M/\max(F,M)$ or the upper miss ratio when its rounded improvement is selected. Add $10^{-12}$ to this fraction and cap at one. Average the two prices in (47) with this miss fraction after raising the crossing estimate and clipping the miss estimate as above. Subtract $\epsilon$, round down to millionths and take the better of this price and the earlier one. The chord can be skipped when the earlier price already covers every trial. Here $A\ge1.5^{3/2}/4$, $C_+\ge A_+^2/3$, all squared terms are below 500 and both clipped quotients lie in $[0,1]$. The [elementary error allowances](#numerical-allowances) cover the new operations, including absolute error below $10^{-9}$ in this last average. These calculations await independent review. No human has read this.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the two outcomes of (46), the comparison with the original charge and the two box steps in `WallStep.stop_chord`, `WallStep.stop_original`, `WallStep.stop_lower` and `WallStep.stop_upper`. The bounds on the costs, the chord endpoint comparisons, the inequality on $tC$ and the probabilistic inputs are hypotheses or on paper.

## Excluding impossible winners

**Paper.** An inherited ceiling that reaches beyond the first searched point can rule out some winning locations. This test needs no new Brownian integrals. Apply it on the **adverse side only** of (13). The continuous comparison and its use in mixtures have not had independent AI review. No human has read this.

### Carrying a longer constraint

Fix $1/4<\rho<1/2$. In duration-four time the longer version of slope $H$ requires
$$
     Y(u)/u\le H+\frac A8
     \begin{cases}
          u-1&\ell>4,\\
          (u-1)_+&\ell\le4
     \end{cases}
      \qquad(0<u\le4\rho).                                     \tag{48}
$$
This includes (32) through the quarter. At a split take the same old endpoint slope as for (32). If the old constraint reaches fraction $p\rho$ of the parent on the arm of fraction $p$, the new constraint holds through $\rho$ of the child. Indeed when $\ell\le4$ use $(pu-1)_+\le p(u-1)_+$. Above four use $pu-1=p(u-1)-(1-p)$, with the child allowed to replace $u-1$ by its positive part. The old ordinate ratio is multiplied by $\sqrt p$ and the new signal is $A p^{3/2}$. These identities give exactly the old endpoint subtraction in (32).

At the new endpoint suppose $1-1/(4p)\ge\rho$. Use the rightmost bound of (33) with the noise term added, that is
$$
    H=A p^{3/2}\left(\frac1{2p}-\frac78\right)
                       +\max\left\{\frac z4,\frac z{4\sqrt{1-p}}\right\}.
$$
For $x=u/4$ above $1/4$ the signal inequality still holds with $k_s=1/2$ because the coefficient after using (33) is then constant in $x$. Both lengths use this same coefficient there. In the noise term the denominator $2(\sqrt{1-p}+\sqrt{1-p+x/(1-x)})$ lies between $4\sqrt{1-p}$ and $2(\sqrt{1-p}+\sqrt{3p})\le4$ on the actual support, by Cauchy–Schwarz. The shorter line with the more precise slope from eight subintervals remains available too.

### Removing the adverse part

Use the same pair of straight quarter lines as reference in (12)–(17). In the orientation where $p$ is measured from an endpoint carrying (48), a feasible pin with $1/4\le p\le\rho$ must satisfy
$$
          \frac z2\sqrt{\frac{1-p}{p}}\le H+\frac A2(p-1/4).     \tag{49}
$$
This is (48) at $u=4p$, using $Y(4p)=2z\sqrt{p(1-p)}$. Only the shorter arm can violate this test inside the specified reach. If a whole box violates (49), it has no actual pin mass. Omit its adverse atom, retaining its **entire loose mass** in the cumulative calculation. In the virtual recursion (16) one can assign the starting price to this box, giving exactly this prescription. The test applies separately to each orientation even if the two straight slopes coincide. Only equal labels, including their reaches, allow one to omit the reflected orientation and halve the cumulative mass.

In (29) the short contact need only control the old endpoint for a distance $3/16$ of the parent. So require $p\rho\le3/16$ when using that contact to transmit (48). The longer label at the opposite endpoint can be used throughout the mixture. Infeasibility there concerns the true history and is inherited by almost every component since the true search measure is their positive mixture. The chord in (46) and any transmission to the next generation are justified under the true history before using (29). These arguments never impose the artificial component as a conditioning variable on a grandchild.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the two old-endpoint inequalities, the noise denominator and the strict exclusion test in `WallStep.reach_short`, `WallStep.reach_long`, `WallStep.reach_denominator` and `WallStep.reach_exclude` given the respective coefficient, square and box bounds. The comparison of measures is on paper.

## A ceiling for cheap pins

**Paper.** A height band can be priced by changing the ceiling only at locations where the split can be cheap. A pair of ordinary bridge survival probabilities suffices. The test works for every incoming upper history, including a history with contacts. There is no entrance derivative to enclose and no integration over winning locations in the test itself. No human has read this and it has not had independent AI review.

### One height step

Use the notation of (14) with $T=M-A$ and center the time coordinate at two, so $x=u-2\in[-1,1]$ and $h=\sqrt{1-x^2/4}$. The event $T\le t$ has ceiling
$$
             C_A(t,x)=t h+A(h-h^2)
$$
on the duration-four bridge. Use a nonnegative score with a conditional lower mean $q$ at the signed pin, for instance $\min(1,z^2)$ with $z=T+A(1-h)$. At the beginning $a$ of a band $[a,b]$, suppose the capped mean is at least $v>0$. Take any continuous $D(x)\in[0,1]$ such that $v(1-D(x))\le q$ throughout the band, and $\epsilon>0$. Let $F_A(t)$ and $G_A(t)$ denote the **free** probabilities of staying below $C_A(t,x)$ and $C_A(t,x)-\epsilon h D(x)$ respectively. Then the mean under the actual restrictions through $b$ is at least
$$
       v\left(\frac{G_A(a)}{F_A(a)}\right)^{(b-a)/\epsilon}.       \tag{50}
$$

To prove this, let $P$ be the free density of $T$ weighted by $D(X)$ at the winning location $X$ in centered coordinates. We claim
$$
       P(t)/F_A(t)\le\epsilon^{-1}\log(F_A(a)/G_A(a))=:r
                          \qquad(a<t<b)
$$
almost everywhere. First $F_A(t)/G_A(t)$ decreases in $t$. Extend $h$ linearly to zero at the bridge endpoints. This function is concave. Translating it by a positive multiple $c$ in the two ceiling tests multiplies the probabilities by the respective conditional means of
$\exp(-c\int h'\,dY-c^2\int |h'|^2/2)$. Indeed apply the Gaussian translation formula with shift $-ch$ to the path. This functional decreases in the ordinates by integration by parts. Conditioning on the smaller ceiling thus gives the greater multiplier by association. One may approximate the shift by concave polygons.

Next use the free probability $F_{A,\delta}$ for the ceiling decreased by $\delta hD$. For $0<\delta<\epsilon$ log concavity in $\delta$ gives
$$
  \frac{F_A(t)-F_{A,\delta}(t)}{\delta}
       \le F_A(t)\frac{\log F_A(t)-\log F_{A,\delta}(t)}{\delta}
       \le r F_A(t).
$$
Use finite Gaussian grids and a dense limit for log concavity. Integrate against any continuous nonnegative test function supported in $(a,b)$. On each path the perturbed maximum $T_\delta$ is that of the old contrast plus $\delta D$. It satisfies $0\le T_\delta-T\le\delta$ and $(T_\delta-T)/\delta\to D(X)$ by uniqueness of the old maximizer and compactness. Thus the integral on the left tends to the integral against $P$, by averaging the test function over $[T,T_\delta]$ with divisor $\delta$. This proves the claim without differentiating a boundary crossing probability at a prescribed time.

Now use the actual capped mass $F$ and capped **score integral** $H$ under any incoming upper restrictions. By (12) the actual weighted density is at most $rF$. For $W(t)=v\exp(-r(t-a))$, the pin estimate gives $q-W\ge-W D$. Hence $H'-W F'\ge-WrF$ almost everywhere. The absolutely continuous function $H-W F$ is nondecreasing, proving (50). For an unbounded score one may first use its conditional lower mean if that mean is bounded, as in the application here.

### A uniform step for a signal interval

Let $l\le A\le s$ and use a common profile $D$ and price $v$. The same calculation holds uniformly with the ratio in (50) replaced by
$$
    \left(1-\frac{0.08(s-l)^2}{8}\right)
    \min_{J\in\{l,s\}}\frac{G_J(a)}{F_J(a)},                      \tag{51}
$$
provided the factor is positive. Indeed $\log G_A$ is concave by the same Gaussian argument. In the other direction $\log F_A+A^2\|\psi'\|_2^2/2$ is convex, where $\psi=h-h^2$ on the search and is extended linearly to zero at the ends. Gaussian translation reduces this to log convexity of a Laplace integral by Hölder's inequality. On the search $|\psi'|\le|x|/4$, so $\|\psi'\|_2^2\le1/24+2(\sqrt{3/4}-3/4)^2<0.08$. Interpolation of the quadratic costs at most the indicated amount on the log scale. Use $e^{-y}\ge1-y$.

For the truncated squared noise take
$$
  d(x)=\max(0,a+l(1-h),-b-s(1-h)),\qquad
  D(x)=\max(0,1-d(x)^2/v).
$$
For $v\le1$, this works since $|z|\ge d(x)$ everywhere in the box. If $D=0$ throughout the search one may keep the same price. This test uses a whole band of possible pins, including both signs of their noise.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the pin inequality, the absolutely continuous comparison and the last affine interpolation step in `WallStep.profile_pin`, `WallStep.profile_band` and `WallStep.profile_interpolate`. The mass and derivative inequalities, the trial function's differential equation, and the convexity and concavity estimates are hypotheses. The Gaussian arguments are on paper.

### A split price through length 24

**Computer-assisted.** Let $10\le A\le30$ and take any incoming upper restrictions as in (12). At the signed winner let $z$ denote its standardized noise. Then
$$
                        E\min(1,z^2)\ge0.136789.
$$
The same bound applies to the [partial switch payment](cart-wedge.md#1-a-payment-for-a-small-negative-switch) truncated at 1 or at $(7/4)^2$, since $A^2/6>(7/4)^2$. In particular on the physical length interval $[12,13]$ the bound is 0.137592. The computation and proof await independent review. No human has read this.

Divide the signal range into 80 closed intervals of width $1/4$. For a signal interval $[l,s]$ start at $T\le-3.5$ with price 1 if $1+0.134s\le3.5$, since $z\le T+0.134s$. Otherwise start with 0.75. Indeed the midpoint noise is then at most $-3.5$. At each $r=i/8$, $1\le i\le8$, use the decreasing event $Z\le-r$ everywhere in the search, where $Z=Y/h$. By association given the midpoint restriction, drop all other upper tests, including the rest of the cap. Given a midpoint at most $-3.5$, [the two Brownian motions](cart-barrier.md#1-a-boundary-with-one-junction) need only stay below $3.5-r\sqrt3$ until time 2. Thus reflection gives a probability at least
$$
      [2\Phi((3.5-r\sqrt3)/\sqrt2)-1]^2 .
$$
For the quantities before squaring use the lower bounds
$(978,968,954,936,911,879,838,787)/1000$. [The rational test](../sim/cart/gate/test_witness_price.py) integrates the degree-11 Taylor lower polynomial of $\exp(-u)$ with $u=x^2/2$, using $0.797<\sqrt{2/\pi}$ and upper bounds $1.733,1.415$ on the radicals. Weight the squares by $(2i-1)/64$ to get $48838855/64000000>0.75$.

Use (50) and (51) with bands of width $1/16$ from $-3.5$ to 1 and perturbation $\epsilon=1/8$. The price is nonincreasing and above 0.05, checked. If $\max(0,a,-b-0.134s)^2$ is above the current price by at least $10^{-8}$, keep it. Otherwise multiply the price by the square root of $0.999375$ times the smaller of the two lower ratios and round down in millionths. Above $T=1$ the truncated charge is one. [The computation](../sim/cart/gate/height_profile.h) takes the minimum of all applicable prices when invoked on a range of lengths. For $12\le i<24$, a signal cell $[j/4,(j+1)/4]$ meets the image of $[i,i+1]$ precisely when $j^2\le(i+1)^3$ and $i^3\le(j+1)^2$.

Here are details of the two directed integrals. Use the same [Gaussian quadrature and floating-point assumptions](#enclosures-for-the-height-calculation) as for the location tables. On each half of the search take 28 segments of length $d=1/28$. For the upper mass interpolate $C_A(a,x)$, adding $10^{-8}$. Its curvature $A/2-(A+a)/(4h^3)$ lies between zero and $(A-a)/4$. For the lower mass subtract $(A-a)d^2/32$ and $10^{-8}$ from its chords. Also subtract $1/8$ times the following upper polygon for $D$, which suffices since $h\le1$.

On $0\le x_0\le x\le x_1\le1$ first use the constant bound obtained by putting $h(x_0)$ in the term with $l$ and $h(x_1)$ in the term with $s$ in $d(x)$. A second bound is the chord of $D$ with both ends raised by
$$
 \frac{d^2}{4v}
   \left[\left(\frac{s x_1}{4h(x_1)}\right)^2
                   +\frac{\sqrt v\,s}{4h(x_1)^3}\right].
$$
Indeed $|h'|=x/(4h)$ and $|h''|=1/(4h^3)$. Where $0<D<1$ the active noise term has magnitude at most $\sqrt v$, giving this interpolation bound from the lower curvature bound of $D$. Its first derivative is continuous at transitions to one, and jumps only upwards at transitions to zero. Choose the bound with smaller sum of endpoint values **for the entire segment**, then take the larger incident value at each shared knot. Use symmetry for the other half.

Apply the [direct cumulative integration](#two-ways-of-bounding-the-preceding-mass) without terminal factors. The thresholds are in $(-4,5)$, checked. Truncate below $-7$, losing at most $114\bar\Phi(7)<2\cdot10^{-10}$ in free mass. For scaled panel width $w$ and maximum incident absolute rise $L$ in step units use $0.40 w^2+0.90 Lw<7.01$, checked with 0.001 added to $L$. This allows width below 4.19. The ellipse estimate at parameter 3.5 gives scaled kernel modulus below $4\phi(0)e^{7.01}<2000$. In units of the step deviation the integration ranges have length below 75. The one-kernel estimate keeps the preceding mass below 2. Thus all 57 replacements together cost at most
$$
  5.02\cdot75^2\frac{4\cdot3.5^{-44}}{1-1/3.5}
       \cdot2000^2\cdot 2\cdot57 < 10^{-10}.
$$
The first and last unit normal factors satisfy the same modulus bound. At most 1024 nodes occur per knot. In the knot formulas $h>0.866$, $v\ge0.05$ and $A\le30$. Even allowing $100\cdot2^{-52}$ relative error on positive products, using absolute sums in differences, the noise terms have absolute error below $10^{-11}$, and squaring on the active region and forming the lifted bounds costs less than $10^{-9}$ in the roof. A term beyond the active region can be clipped before this comparison. The abscissae in step units have absolute value below 38 and the tabulated node errors cost less than $10^{-13}$ there. Use the same directional paddings of $10^{-10}$ on exponentials or weights and $10^{-8}$ on passage factors as in the direct cumulative integration. Allow $10^{-9}$ relative and $10^{-8}$ absolute in either direction on the final mass. Subtract $10^{-6}$ in **millionth units** before the last integer conversion. The remaining operations are a fixed number of positive products, ratios, a minimum and a square root with result before conversion at most $10^6$, so this covers their rounding.

## Combining the two density orders

**Paper.** There is a sharp lower price for the joint relaxation given by (2) and (12), both on a finite table and over continuous heights. It carries unused positive surplus forward **at each location**. In a two-band example this changes the answer from $21/8$ to $13/4$. The attaining ratios need not come from a Brownian history. This argument has not had independent AI review. No human has read this.

### Finite heights

Start with loose mass $D_0>0$ at price $v_0$ and arbitrary positive initial mass ratio $H_0$. At step $i$ let $b_{ij}\ge0$ be added loose masses at locations $j$ and $d_{ij}$ the prices there. Put $D_i=D_{i-1}+\sum_j b_{ij}$. The actual masses added are $g_{ij}b_{ij}$. Put $g_{0j}=H_0$ and write $H_i$ for total actual mass divided by $D_i$. The constraints are
$$
          0\le g_{ij}\le\min(g_{i-1,j},H_{i-1}).
$$
Initialize $S_{0j}=0$. In increasing order of $i$ solve
$$
 \begin{aligned}
  D_{i-1}(v_{i-1}-v_i)&=\sum_j(-X_{ij})_+ ,\\
  X_{ij}&=S_{i-1,j}+b_{ij}(d_{ij}-v_i),\qquad S_{ij}=(X_{ij})_+ .
 \end{aligned}                                                     \tag{52}
$$
This is (13) with $S_{i-1,j}/b_{ij}$ added to each positive-mass price. The left side decreases strictly in $v_i$ and the right side increases weakly, giving a unique solution at or below $v_{i-1}$.

Let $Q_i$ be actual price integrated through step $i$. Then $Q_i-D_iH_iv_i\ge\sum_j g_{ij}S_{ij}$. Indeed the change in trial price releases $H_{i-1}$ times the left side of (52). For each column,
$$
 g_{i-1,j}S_{i-1,j}+g_{ij}b_{ij}(d_{ij}-v_i)
        \ge g_{ij}S_{ij}-H_{i-1}(-X_{ij})_+ .
$$
Use $g_{i-1,j}\ge g_{ij}$ on the previous balance and $g_{ij}\le H_{i-1}$ on the shortfall. This proves the induction.

For attainment at step $n$, normalize $H_n=1$ and put $g_{n+1,j}=0$. Work backwards with $J=\{j:S_{ij}>0\}$,
$$
 H_{i-1}=\frac{D_i H_i-\sum_{j\in J} b_{ij}g_{i+1,j}}
                  {D_i-\sum_{j\in J} b_{ij}},\qquad
 g_{ij}=\begin{cases}
         g_{i+1,j}&j\in J,\\
         H_{i-1}&j\notin J .
        \end{cases}                                               \tag{53}
$$
Each denominator is at least $D_{i-1}$. The next ratios are bounded by $H_i$, so $H_{i-1}\ge H_i$. These choices satisfy the total mass identity and both orders. Equality holds at every use of the previous balance and every use of the shortfall inequality. Final positive balances have zero ratio. Thus $v_n$ is attained, and one may rescale all ratios by a common positive factor.

For example take unit masses, initial price 5 and the two rows $(6,2)$ and $(0,6)$. Both rules give $7/2$ after the first row. The balance in column one is $5/2$ and the other is zero. Thus (52) gives $13/4$, compared with $21/8$ from (13). [The rational implementation](../sim/cart/gate/witness_price.py) returns the attaining ratios as well as the price. [The test](../sim/cart/gate/test_witness_price.py) checks feasibility, normalization and equality on 729 arrays with three rows, including a null cell.

### Continuous heights

On $[a,b]$ take loose density $f(x,t)\ge0$ of finite integral, bounded nonnegative pin prices $d(x,t)$ and initial $D(a)>0,v(a)\ge0$. All data are measurable. Write $D'(t)=\int f(x,t)\,dx$. In the relaxation let $g(x,t)$ be the actual to loose density ratio, nonincreasing in $t$ at each location and bounded between zero and $H(t)$, the cumulative mass ratio. Thus $(DH)'=\int gf\,dx$ with $H(a)>0$ finite. Use absolutely continuous cumulative masses. The [fixed-location order](#the-two-comparisons) and the [location comparison](#one-bound-across-all-winning-locations) give exactly these inequalities on positive support for the straight-line references. Null sets may be ignored. No averaging of the first order across different $x$ is needed.

For continuous $v$ define the running shortfall $L_x$ and unused balance $S_x$ by
$$
  I_x(t)=\int_a^t f(x,s)(d(x,s)-v(s))\,ds,\qquad
  L_x(t)=\max_{a\le u\le t}(-I_x(u)),\qquad S_x=I_x+L_x .
$$
Use the unique solution of
$$
          v(t)=v(a)-\int_a^t\frac{L'(s)}{D(s)}\,ds,\qquad
                          L(t)=\int L_x(t)\,dx .                  \tag{54}
$$
Indeed $L_x$ is absolutely continuous with derivative bounded by $|I'_x|$ and increases only where $S_x=0$. These claims follow by bounding its increment on each interval by the variation of $I_x$ there and using continuity where $S_x>0$. The running maxima are measurable by rational approximation. Fubini gives absolute continuity after integration over $x$. For two candidates the difference of the running shortfalls after integration is bounded through $t$ by $\int_a^t D'(s)|v_1(s)-v_2(s)|\,ds$. Integration by parts against $1/D$ therefore bounds the difference of the two right sides of (54) by this last quantity divided by $D(a)$. Iteration gives a uniformly convergent series of successive differences by the exponential series, and the same factorial estimate gives uniqueness.

Let $Q$ be the actual accumulated cost with initial price $v(a)$. The change in $Q-DHv$ is the integral over locations of
$$
              g(x,t)\,dS_x(t)+(H(t)-g(x,t))\,dL_x(t).
$$
The second term is nonnegative. The integral of the first is at least $g(x,b) S_x(b)$ by integration by parts. This proves the lower bound.

For the reverse construction let $\tau_x(t)$ be the first zero of $S_x$ in $[t,b]$, or $+\infty$ if there is none. It is measurable by taking minima on compact subintervals with rational approximation. Set $H(+\infty)=0$ and solve backwards
$$
 H(t)=1+\int_t^b\frac{\int f(x,s)(H(s)-H(\tau_x(s)))\,dx}{D(s)}\,ds .
$$
Start the iteration with one on the finite interval. It preserves nonnegative nonincreasing functions there. The backwards factorial estimate with $2D'/D(a)$ gives uniform convergence and uniqueness. Set $g(x,t)=H(\tau_x(t))$. This gives both orders, since $\tau_x(t)$ is nondecreasing and at least $t$. Differentiating gives the required mass identity. The ratio equals $H$ where $L_x$ increases and is constant on every open interval of positive balance. At the right end $g(x,b) S_x(b)=0$. Thus both integrated terms vanish, including any jumps of $g$ at zeros of $S_x$. This proves attainment of (54) in the relaxation.

### Using box enclosures

For a finite band keep $S(x)$ **per unit location** and a nonnegative global reserve $Z$ with
$$
     Q-DHv\ \ge\ H Z +\int g_{\rm old}(x)S(x)\,dx .
$$
Here $g_{\rm old}$ can be the left limit at the band entrance, and the initial reserves are zero. Spread $S(x)$ uniformly over the band width $\delta$. At trial $w\le v$ use
$$
 X=S(x)/\delta+f(d-w),\quad S_{\rm new}(x)=\int_{\rm band} X_+\,dt,\quad
 Z_{\rm new}=Z+D(v-w)-\iint_{\rm band}(-X)_+\,dt\,dx .
$$
When $Z_{\rm new}\ge0$ the invariant holds again. Indeed $g_{\rm old}$ dominates $g$ within the band, which dominates its value at the exit and is at most the preceding $H$. Apply the column inequality pointwise. The total ratio cannot increase. This permits any smaller nonnegative stored local balances.

Suppose a location box has uniform [atom bounds](#using-the-cumulative-mass-at-both-edges) $F,B,e$, with common box area absorbed in the masses. Let $s$ be the previous uniform lower balance per unit location times the box width in location. For $B>0$ replace $e$ by $e'=e+s/B$ in (13) and (17), allowing downward rounding. Indeed for a center $y\le w$ the lower bound on $s+f(d-y)$ in these area units is
$\min(F(e'-y),B(e'-y))$, by adding $s$ to the original estimate. In the expression for $Z_{\rm new}+D_{\rm new}(w-y)$ the band contribution is the minimum of $f(w-y)$ and $s+f(d-y)$, giving (17) with the shifted price. This expression is nondecreasing in $w$. Thus the same division by the upper cumulative mass can raise the trial price, up to $v$, keeping $Z_{\rm new}\ge0$. The center quantity to carry is now a lower bound for $Z_{\rm new}+D_{\rm new}(w-y)$. A valid local balance for the next band is
$$
          \max(0,s+F(e-v)_+-B(v-e)_+).
$$
This uses the **unshifted** price and the previous upper limit $v$ on the trial. Null atoms need no shift. The argument requires a common location coordinate and a fixed reference across heights. It does not authorize pooling two orientations with distinct histories.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the column inequality, backward mass calculation and price shift in `WallStep.joint_column`, `WallStep.joint_backward` and `WallStep.joint_shift`. The ratio orders, balance conditions and original atom inequality are inputs. The continuous argument and finite induction are on paper.

**Computer-assisted.** In the [location calculation](#length-height-and-location-cells), use 64 columns in $x$ for each required orientation at a fixed pair of labels. At every length in the default table start a separate zero balance for each column, measured in integer price times integer mass. For an adverse atom add $\min(v-e,\lfloor s/B\rfloor)$ to its price. Update the balance by the displayed formula with the original $e$, even for a favorable atom. For a wholly impossible pin or a skipped box with $d\ge C_*$ keep the old balance, assigning the starting price to the loose pin. A positive increment is at most $10^9\cdot10^{16}$ per band since the lower mass $F$ is below $10^{16}$. The balance over at most 193 bands and the subtraction with $B\le2\cdot10^{18}$ fit signed 128 bits. Apply the shift only in (13) and (17). The loss in (19) and the mass-one estimates in (20) use the unshifted prices at this node, with the improved estimates already available on the children. The numerical calculation has not had independent AI review. No human has read this.

## Allocating the initial surplus across locations

**Paper.** There is a sharp variational formula combining (27) with **both** density orders in (54). At the first height one can set aside some of the initial price to pay for a later improvement of a child law. A separate nonnegative transfer at each height can do the same thing later. This matters even for two locations. The example below gives $2/(3(2-e^{-1}))$ instead of $1/3$. Sharpness is for the stated relaxation. Brownian histories impose further restrictions. No human has read this and there has been no independent AI review.

### The relaxation and the test

Take a finite set of locations with counting measure or a compact interval with Lebesgue measure $dx$. Use the notation of (54) on $[a,b]$, normalizing $H(a)=1$, with initial loose mass $D_0>0$ at price $v_0$. Define
$$
 r(x,t,s)=\sum_j\min(A_j(x,t),B_j(x,t)s),\qquad s\ge0
$$
with finitely many nonnegative measurable coefficients, $A_j$ integrable and $B_j$ bounded. For (27) these are $fh_j$ and $h_j/\gamma_j$ for a **free** parent using the original unit coefficient on both child costs. Smaller coefficients work. For the two-line parent use [the corresponding derivative estimate](#cost-of-the-whole-subtree).

Represent each nonincreasing $0\le g(x,\cdot)\le1$ by the tail of a probability $\mu_x$ on $[a,b]$. Put any initial drop at $a$ and the remaining terminal value at $b$. Thus $g(x,t)=\mu_x([t,b])$ up to immaterial endpoint choices. Write $\mu=dx\,\mu_x(dt)$, $k$ for its density of the absolutely continuous part relative to $dx\,dt$, and
$$
 D(t)=D_0+\int_a^t\int f\,dx\,du,\qquad
 M(t)=D_0+\int_a^t\int fg\,dx\,du,\qquad H=M/D .
$$
Impose $g\le H$ almost everywhere. This also ensures $H$ is nonincreasing. At the end use the relaxed total cost
$$
 Q=D_0 v_0+\iint\left(f d g+
          \sup_{s\ge0}\{g r(x,t,s)-ks\}\right)dx\,dt .           \tag{55}
$$
Here $d$ is the lower pin price before any improvement from (27). For the Brownian application $k=g\sum_j\rho_j$ almost everywhere on positive support, by the arm factorization and differentiation of monotone functions. Indeed disintegrating the singular part of $\mu$ leaves singular measures for almost every $x$, by Fubini on a supporting null set. The elementary inequality in (27) bounds the supremum by $gf\sum_j(h_j-\gamma_j\rho_j)_+$. A singular fall of $g$ is free. Thus (55) is a lower estimate for actual cost through $b$ after the indicated normalization. Both omitted tails must still be paid, the left one at $v_0$ and the right one at the price being claimed.

For an absolutely continuous nonincreasing price $v$ and nonnegative balances $S_x$ absolutely continuous in height, a certificate is
$$
 \begin{split}
 \int S_x(a)\,dx &\le D_0(v_0-v(a)),\\
 \int [S'_x-f(d-v)-r(x,t,S_x)]_+\,dx &\le -D v'
                              \quad\text{almost everywhere}.     \tag{56}
 \end{split}
$$
Use measurable balances with integrable initial values and derivatives. Then $Q\ge M(b)v(b)$. Indeed write $\lambda$ for the positive part in (56). The derivative of accumulated cost less $Mv$ is at least
$$
       \int (g S'_x-k S_x-g\lambda)\,dx - M v'
                     \ \ge\ \int (g S'_x-k S_x)\,dx .
$$
For the last step use $g\le H$ and the budget in (56). Integrating the last expression gives at least $-\int S_x(a)\,dx$ by integration by parts, since $S_x\ge0$ also on the singular part of $\mu$. Equivalently integrate $S'_x$ up to each drop time and use Fubini. The product $k S_x$ is integrable since $\mu_x$ has mass one and $\sup_t S_x(t)\le S_x(a)+\int |S'_x|$. This proves the certificate. The initial inequality is what permits reserving credit before the first band.

### Why the test is sharp

The minimum of $Q/M(b)$ in this relaxation equals the supremum of $v(b)$ in (56). In fact any $w$ strictly below the minimum can be certified. Here are details for measurable inputs, avoiding any assumption of smooth minimizing ratios.

Before imposing $g\le H$, the measures $\mu$ of fixed marginal $dx$ form a convex weakly compact set on the compact product. Use ordinary disintegration for its conditional probabilities. For **any** integrable $C$, the functional $\iint C g$ is continuous on this set. For continuous $C$ integrate first to the drop time. For the general case approximate in $L^1$, using $g\le1$. Thus all constraints $\iint\lambda(g-H)\le0$ for continuous $\lambda\ge0$ are closed and together give the required order. The constant ratio one is feasible.

For fixed $\mu$ the integrated supremum in (55) equals
$$
 \sup_{T\ge0\ \mathrm{continuous}}
       \left\{\iint g r(x,t,T)\,dx\,dt-\int T\,d\mu\right\}.
$$
Indeed first maximize over a growing finite list of nonnegative rationals containing zero. Use a measurable maximizing choice off a null set supporting the singular part of $\mu$, and zero on that set. Approximate each bounded choice by nonnegative continuous functions in $L^1(dx\,dt+d\mu)$, using the uniform Lipschitz bound $\sum_j\|B_j\|_\infty$ for $r$. Monotone convergence gives the equality. This also proves lower semicontinuity of $Q$ and attainment of the minimum ratio.

Fix $w$ and minimize $Q-wM(b)$, adding $\iint\lambda(g-H)$ as a penalty with arbitrary continuous $\lambda\ge0$. Move the supremum over $(T,\lambda)$ outside the minimum over all fixed-marginal measures. To justify the interchange, for any level strictly below the original minimum, the open sets on which a fixed pair beats this level cover the compact set of measures. Take a finite subcover. The vector of the finitely many payoffs has compact convex image disjoint from the closed orthant where all payoffs are at most that level. Strict separation gives a nonnegative weighted average beating the level everywhere, with weights normalized to sum to one. The average pair does at least as well by concavity in $T$ and linearity in $\lambda$. This proves the interchange.

For a fixed pair put
$$
 v(t)=w+\int_t^b\frac{\int\lambda(x,u)\,dx}{D(u)}\,du,\qquad
 c(x,t)=f(x,t)(d(x,t)-v(t))+\lambda(x,t).
$$
Expanding $H$ and interchanging integrals, the minimum for the pair is
$$
 D_0(v_0-v(a))-\int q_x\,dx,\qquad
 q_x=\max_{a\le s\le b}\left\{T(x,s)-
            \int_a^s(c+r(x,t,T))\,dt\right\}.                   \tag{57}
$$
The maximizing time is the worst possible drop time at that location. Indeed one may minimize separately in each conditional probability. The integrands are continuous in the drop time for almost every $x$, so measurable choices within any given tolerance follow by enumeration of a countable dense set. Note $q_x\ge T(x,a)\ge0$.

For $w$ strictly below the minimum, $M(b)\ge D_0$ gives a strictly positive margin. Choose a pair in (57) still giving a positive value. Now take
$$
              S_x(s)=q_x+\int_a^s(c+r(x,t,T))\,dt .
$$
By construction $S_x\ge T\ge0$. Since $r$ is nondecreasing, the second integrand in (56) is bounded by $\lambda$. The first inequality follows from the positive value in (57). This proves sharpness without needing differentiable multipliers or an optimizer of the dual problem.

### Exact checks on boxes

For each location box use constant bounds $F,B,e$ as in (17) in **density per height** units with location width included. Use lower coefficients for each $\min(A_j,B_j S)$, absorbing the location width in $A_j$ and in the stored $S$ only. Spread this balance uniformly over the location box. The positive part in (56), integrated over the box, is then bounded by
$$
       [S'-\min(F(e-v),B(e-v))-\sum_j\min(A_j,B_j S)]_+ .        \tag{58}
$$
Require the atom hypotheses throughout the trial price range. On a band with affine $S,v$ this expression is convex in time. Compare the sum to $-D_-v'$ using any affine lower bound $D_-$ on the preceding loose mass throughout the band. Both endpoints suffice. In particular one can use the lower mass at the start, increasing it by the sum of the $F$ per unit height. The [rational checker](../sim/cart/gate/witness_price.py) in `budget_price` requires the caller to provide such bounds.

For an exact example take two locations, $D_0=v_0=1$, heights $[0,2]$, zero ordinary pin prices and density one only at the first location in the first unit and the second location in the second unit. Use $r=\min(1,S)$ in the first active cell and zero elsewhere. Put $V=1/(2-e^{-1})$. Until time one take $v=V$, $S_1(t)=V(1-e^{t-1})$, $S_2=0$. Then take $v=2V/(1+t)$ with both balances zero. Both budgets in (56) are equalities. Conversely take $g_1=e^{-t}$ until time one and zero afterwards, and $g_2=(2-e^{-1})/2$ throughout. The first ratio lies below its cumulative average. The second equals the average from time one and is below it earlier. The bonus in (55) vanishes and the mean is exactly $2V/3$. Omitting the bonus permits both ratios one and gives $1/3$. Omitting the aggregate cap permits $g_2=1$ with the same first ratio and gives a mean of $1/(3-e^{-1})<2V/3$.

The [test](../sim/cart/gate/test_witness_price.py) uses $n=128$ equal bands per unit. Replace $e^{-1}$ by $(1-1/n)^n$ in $V$ and $e^{t-1}$ by $(1-1/n)^{n-i}$ at knot $i$ of the first unit. On the second unit multiply this revised $V$ by $(2n-1)/(2n+i-1)$ at knot $i$. The rational checks give more than 0.407573, and reject an increase of $10^{-12}$ in the last price alone. This example tests the method only. The [long-root bound](cart-propagation.md#8-one-long-root) uses the simpler location balances without this optimization.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the column inequality, finite summation and convex interpolation in `WallStep.budget_column`, `WallStep.budget_sum` and `WallStep.budget_mix` assuming the charged rates, order, budget and endpoint estimates. The probability inputs, integration and separation argument are on paper.

## Child laws with a line already present

**Paper.** The [height derivative comparison](#a-differential-inequality-for-a-continuous-height-range) extends to a parent reference with either or both straight quarter lines of (14). At a pin, zero logarithmic rate of the ratio to this reference forces the **whole** child law to agree with the reference, even on the part covered by the old line. A quantitative bound uses a two-time covariance under the reference alone. Its coefficient can be large. It has not had independent AI review. No human has read this.

### Statement

Use an interior signed winner and a true history implying the two reference lines, allowing either line to be absent. Work on one arm of fraction $p$ with opposite fraction $q=1-p$, in the unit coordinates of (21) running from the outer endpoint to the winner. Write $Y$ for its centered noise bridge. Denote the conditional reference and true laws at this pin by $\nu,\mu$. Both retain the signed ceiling. In the notation of (21), $R_j$ now compares the actual kernel with the kernel **including** the reference line, and $D_j=R_j(m-\delta)/R_j(m)-1$ at positive density. Set $r=1/(4p)<1$ if there is a line, $r=0$ otherwise. Fix $r<c<1$ and use
$$
 L_c=\sqrt q\,\frac{c-r}{(1-r)\sqrt{c(1-c)}},\qquad
 \tau=\left(1+\frac1{\exp(\sqrt{8/\pi}\,\delta L_c)-1}\right)D_j .
$$
Let $\Delta_a$ denote total variation distance on the observations $[a,1]$. For $0<a<c$, ordinary real thresholds $u,w$ and
$$
 B=\operatorname{Cov}_\nu(1_{\{Y_a\le u\}},1_{\{Y_c\le w\}})>0,
$$
we have
$$
             \Delta_c\le\tau,\qquad
             \Delta_a\le(1+1/B)\Delta_c .                         \tag{59}
$$
The first bound comes from moving the pin. The second holds for arbitrary further upper tests, without moving the pin at all.

### Moving the pin past the end of a line

As for (23), first take finite grids and positive gaps. Lowering the height by $\delta$ raises the incoming constraints, including the reference, by $k t$ in centered coordinates, where $k=\delta\sqrt q$. The signed ceiling decreases. On the revealed grid from $c$ to $d<1$ the conditional probability of the extra tests at the lower height and ordinates $y$ is at least the old probability at $y-kt$. Indeed extend $kt$ on the unobserved left by the same line all the way to zero, so on subtracting it the reference line is exactly aligned. Use the linear return to zero on the right. The signed ceiling is tighter after this subtraction, so the conditional comparison in (23) still holds.

The reference law itself can now move upwards. Compensate by subtracting
$$
             J(t)=k\min(t,r(1-t)/(1-r))
$$
from the reference bridge at the lower height. This aligns its line and tightens the signed ceiling. The Gaussian change of density from the subtraction is decreasing in the ordinate at $r$, since $J$ is a concave tent with its only slope drop there. Include $r$ in the grid. Association therefore puts the translated law stochastically below the old reference. For $r=0$ there is no translation. By monotonicity of the extra-test probability, (23) holds with the displacement on the revealed grid replaced by
$$
         kt-J(t)=k(t-r)/(1-r)\ge\delta L_c\sqrt{t(1-t)} .
$$
Indeed $(t-r)/\sqrt{t(1-t)}$ increases for $t>r$. The log-concave transition argument and (24) work unchanged with the line in the reference. Use the level-set proof of (21) on $[c,d]$, then the same grid and contact limits and $d\uparrow1$. This gives the first inequality of (59).

### Detecting earlier tests by one later ordinate

First work on a finite grid under the looser bridge law. It is Markov and remains associated under further upper boxes. Write $C=\{Y_c\le w\}$, $P=\nu(C)$ and for $a\le t\le c$ put
$$
                 W_t=P-\nu(C\mid Y_t).
$$
This is nondecreasing in $Y_t$ by the endpoint tilt. It is a martingale by the Markov property. Thus $E_\nu(W_t)_+=E_\nu(-W_t)_+\ge B$, by Jensen and the definition at $a$.

Let $E$ be any upper box on the ordinates from $a$ to $c$, and put $z=\nu(E)$. Then
$$
                  \nu(C\cap E)-Pz\ge B z(1-z).                  \tag{60}
$$
For $0<z<1$, consider each individual test $Y_t\le y_t$ in the box.

* If at some test $W_t\le Bz$ throughout its passing set, conditioning on passing it increases the probability of $C$ by at least $B(1-z)$. In fact the conditional mean of $(-W_t)_+$ is at least its unconditional mean by monotonicity, and that of $(W_t)_+$ is at most $Bz$. All remaining tests increase the probability further by association.
* Otherwise on failure of any test $W_t\ge Bz$, by monotonicity. Split $E^c$ according to the **first** violation. Given that time and its value, the conditional chance of $C$ is at most $P-Bz$ by the Markov property. Summing the disjoint contributions gives (60).

Now impose all extra tests through $c$ only, giving a law $\eta$. On $[a,1]$ its unnormalized density relative to $\nu$ is the product of an upper box on $[a,c]$ and a decreasing factor of $Y_a$ from the earlier tests. Every positive superlevel is again an upper box. For any observation event $A$,
$$
 \nu(A\cap E)-\nu(A)z\le \min(\nu(A),z)-\nu(A)z\le z(1-z).
$$
Integrate (60) over the levels and divide by the normalizer. Then $B$ times the distance of $\eta$ from $\nu$ on $[a,1]$ is at most $\eta(C)-P\le\mu(C)-P\le\Delta_c$. For the remaining box $F$ after $c$, the distance from $\eta$ to $\mu$ is at most $\eta(F^c)\le\nu(F^c)\le\Delta_c$. The first inequality uses conditioning, the second association, the last $\mu(F)=1$. The triangle inequality proves (59) on the grid.

Take dense grids with all edges, both fixed times and the same inward pin gaps in the two laws, then take the contact limits as in (1). To see the passage for the second inequality, one can use the already proved grid estimate $\Delta_c\le\tau$ throughout, giving $\Delta_a\le(1+1/B)\tau$. For the sharper version with $\Delta_c$ itself, use (60) directly in the limiting reference. It passes to every continuous upper test box on $[a,c]$ by dense monitoring, also including fixed point thresholds. The Markov decomposition of the earlier factor at $a$ is given by the ratio of the two left kernels, decreasing by the same endpoint tilt. Contact normalizers are constant in this ordinate. If necessary truncate this factor and use monotone convergence. Neither law has an atom at either fixed threshold. The future box involves no new contact at the winning pin, since the incoming tests have strict slack there. Thus the preceding level integration and conditioning proof applies in the limit as well.

The [finite test](../sim/cart/gate/test_witness_price.py) checks the second inequality of (59) on all 243 upper boxes of a five-site Markov bridge with three values per site, and (60) on all 27 boxes between the two thresholds, with integer weights.

### Cost of the whole subtree

For some $\kappa>0$ depending just on the reference at this pin,
$$
       \Delta_a\le(1+1/(\kappa a))\Delta_c
                           \qquad(0<a\le1/4).                    \tag{61}
$$
Here is the small-$a$ point. Choose $t_0<c$ strictly inside the initial collar before the signed search. There the reference is either free or has just the straight line. Choose $w$ with $0<\nu(C)<1$. The conditional probability of $C$ given $Y_{t_0}=y$ is nonincreasing and nonconstant. Indeed it tends to one as $y\to-\infty$. Before imposing any upper tests the ordinate at $c$ given $y$ is Gaussian with mean tending to $-\infty$ and bounded variance. The tests only lower it, first at positive gaps and then in the entrance limit. All sufficiently negative intervals of $y$ have positive probability by support.

For a line of slope $h$ on this collar write $d=h t_0-y>0$, the terminal gap. Conditional on $y$, the inward gap at $a<t_0$ divided by $\sigma=\sqrt{a(t_0-a)/t_0}$ has the law
$$
       \left|Z+\sqrt{\frac{a}{t_0(t_0-a)}}\,d\,e_1\right|,
             \qquad Z\sim N(0,I_3).
$$
This is the [radial bridge at a contact](cart-contact.md#3-deriving-the-entrance-weight), with a linear boundary. Use $u=ha-\sigma$ in (59). For two fixed terminal gaps $d_2>d_1>0$, the difference of the conditional probabilities of $Y_a\le u$ at these gaps is bounded below by a positive multiple of $a$ for sufficiently small $a$. Indeed the probability of the norm exceeding one is increasing in the shift by slicing the ball parallel to $e_1$. At shift $s=0$ its first derivative vanishes and its second derivative is
$$
     E[(Z_1^2-1)1_{\{|Z|>1\}}]>0
$$
by integration of the translated density and subtraction of the complementary ball. In the free case use $u=0$ and the ordinary conditional normal with mean $ay/t_0$ and deviation $\sigma$. For any two distinct fixed ordinates the difference in the decreasing direction is then of order $\sqrt a$.

By the Markov property the covariance in (59) is the covariance of the two conditional probabilities given $Y_{t_0}$. Both decrease in that ordinate. Choose two separated portions of its support, each of positive mass, on which the probabilities of $C$ are separated by a positive amount. Use the two adjacent endpoints of these portions in the preceding estimate. In the formula for covariance as half the expected product of differences on two independent copies, just the pairs across these portions give $B\ge k a$ for $0<a\le a_0$ with $k,a_0>0$. For $a\ge a_0$ use $\Delta_a\le\Delta_{a_0}$ and reduce $\kappa$ if needed. For instance take $a_0<\min(c,1/4)$ and $\kappa=4ka_0$. This proves (61).

Let $b$ be the child bias and $K$ its full optimally pruned residual. Couple the two laws on nested observations as in the [proof of (22)](#whole-subtrees-at-the-two-pins), now matching two probability measures. The minimum probability of disagreement on each projection is $\Delta_a$. Integrating the savings bound gives
$$
 \begin{aligned}
 E_\mu K &\ge E_\nu K-b\int_0^1 3u^2\Delta_{u/4}\,du\\
         &\ge E_\nu K-b(1+6/\kappa)\tau .
 \end{aligned}                                                    \tag{62}
$$
One may instead integrate (59) with any proved curve of covariance lower bounds. At a differentiability point of $R_j$ with positive density let $\delta\downarrow0$. The price loss is at most $\gamma_j\rho_j$ as in (27), now with
$$
        \gamma_j=b(1+6/\kappa)\sqrt{\pi/8}/L_c,\qquad
        \rho_j=-(\log R_j)' .
$$
In particular if the ratio to the two-line parent reference has derivative zero, both nonnegative arm rates vanish wherever both exist. Equations (59) and (61) then give equality in law on every compact observation away from the remote pin, hence on the full paths by continuity.

This permits (27) and (56) at the true pin with the two-line reference, using lower means for the corresponding **line-restricted** reference children. On a box one needs a proved common coefficient or measurable pointwise bounds. The free-arm credit from (19) cannot simply be substituted for the new reference price. Nor does this argument compare actual grandchildren after conditioning on the artificial mixture in (29). A quantitative next step is to enclose the two-time probabilities by inserting two ordinate thresholds in the killed transition products and to use the resulting integrated bound in (62).

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the two scalar alternatives and the level comparison of (60), the tent displacement and the weighted loss estimate in `WallStep.anchor_low`, `WallStep.anchor_high`, `WallStep.anchor_level`, `WallStep.anchor_shift` and `WallStep.anchor_weight`. The conditional mean, monotonicity and covariance bounds are inputs. The probability arguments are on paper.

## An explicit coefficient from two excursions

**Paper.** The covariance required in (59) admits a bound using ordinary Brownian excursions and just the two ceiling shapes. For example on the box in (65) one may use $\gamma_j=230b$ in (27) for either arm with a reference line already present. The [mean ordinate test](#pricing-a-change-in-the-mean-path) improves this coefficient. The rate method gives a positive improvement over a uniform child price only for sufficiently small rates. The comparison has not had independent AI review. No human has read this.

### Ordered copies

Fix an arm with a straight incoming quarter line. Write $V(t)$ for the ceiling in the unit coordinates of (59). Its endpoints are zero. For a lower comparison use the tent $L$ linear on either side of $r=1/(4p)$, zero at both ends and with $L(r)=d\le0$. Choose $d$ sufficiently negative that $L\le V$ throughout. Let $\mathcal R$ bound the ratio of the reference entrance mass to the entrance mass with zero ceiling, using the same inward pins. Put
$$
 \sigma_t=\sqrt{t(1-t)},\quad y=-d/\sigma_r,\quad
 J(y)=E\exp(y|Z|),\quad Z\sim N(0,I_3),\quad
 K=\frac{9}{\pi e^3},\quad \rho^2=\frac{a(1-c)}{c(1-a)} .
$$
Use thresholds $L(t)-\sqrt3\,\sigma_t$ at $t=a,c$ in (59), for $0<a\le1/4$ and $r<c<1$. Then
$$
 B\ \ge\
 \begin{cases}
        K\rho^2/\mathcal R^2 &d=0,\\
        (K\rho^2)^2/(\mathcal R^2 e^{y^2}J(y)^2)&d<0.
 \end{cases}                                                     \tag{63}
$$

For two independent copies, ask that at both times the first is below the threshold and the second above it. Subtract the probability with the ordering **reversed only at the second time**. This difference equals the covariance by expansion. Swap the paths after their first meeting between the times. This pairs the reversed event with exactly the part of the first event having a meeting. Indeed ordinary bridges with equal return pins admit this swap by the Markov property, and the two identical ceiling tests are preserved. Thus the covariance is the probability of the first event **without** a meeting. This argument first uses positive inward gaps.

In this remaining event strengthen both ceilings to $L$. This only decreases the unnormalized mass. On translating the tent to zero, the event becomes the analogous one for negative excursions with thresholds $-\sqrt3\,\sigma_t$. In each copy the Gaussian change of density at a path $-X$ is
$$
             \exp(d X_r/\sigma_r^2-d^2/(2\sigma_r^2))
$$
in the limit. Indeed only the density at $r$ changes, since the translation is linear on the two parts. For positive gaps use the difference of $-X_r$ from the interpolation of the inward pins in the Gaussian density ratio. The ratio is bounded uniformly for gaps through one since $d\le0$ and $X_r\ge0$. One may pass to the limit in the weighted event by undoing the swap, since the **product** weight is invariant under swapping the two values at $r$. Only the joint laws at $a,r,c$ are then needed. Use the [zero-ceiling entrance limit](cart-contact.md#3-deriving-the-entrance-weight), with $X$ a radial three-dimensional bridge. The normalization costs at most $\mathcal R^2$.

Let $P$ be the resulting unweighted event probability for two excursions. When $d<0$ use Cauchy–Schwarz on this event with the square root of the product weight and its reciprocal. The unconditioned mean of the inverse product weight is $e^{y^2}J(y)^2$. The weighted mass is therefore at least $P^2/(e^{y^2}J(y)^2)$. For $d=0$ keep $P$ itself.

To bound $P$, return to covariance for a single excursion. Its two standardized radii are norms of standard Gaussian vectors with cross covariance $\rho I_3$. Generate these vectors independently conditional on a common standard vector $Z_0$, each with conditional mean $\sqrt\rho Z_0$ and covariance $(1-\rho)I_3$. Then $P$ is the variance of the conditional probability of a norm above $\sqrt3$. Project on $|Z_0|^2-3$, of variance 6. Conditioning back on one vector $Z$, the mean of this last variable is $\rho(|Z|^2-3)$. The radial density gives
$$
 E[(|Z|^2-3)1_{\{|Z|\ge\sqrt3\}}]
       =\sqrt{2/\pi}\,3^{3/2}e^{-3/2}
$$
by differentiating $s^3 e^{-s^2/2}$. Cauchy–Schwarz now gives $P\ge K\rho^2$, proving (63).

### Using only slopes

If $V(t)\le U t$ through $r$ and $V(t)\le W(1-t)$ afterwards, with $U,W\ge0$, use
$$
 \mathcal R=1+\sqrt{2/\pi}\left(U\sqrt{r/(1-r)}
               +W\sqrt{(1-r)/r}\right)+2UW .
$$
Indeed conditional on the ordinate $x$ at $r$, reflection on each segment gives the product $(Ur-x)_+(W(1-r)-x)_+$ in the entrance limit, up to common factors. The entrance limit follows by dominated convergence using $1-e^{-z}\le z$ for $z\ge0$. Bound the product by $(Ur+x_-)(W(1-r)+x_-)$ and divide its integral against $N(0,\sigma_r^2)$ by the integral of $x_-^2$. This upper bound allows a jump at the junction.

In (62) take the coefficient
$$
 \gamma_j=\frac{b\sqrt{\pi/8}}{L_c}
 \begin{cases}
  1+5\mathcal R^2 c/(K(1-c))&d=0,\\
  1+37\mathcal R^2 e^{y^2}J(y)^2(c/(K(1-c)))^2&d<0.
 \end{cases}                                                      \tag{64}
$$
Indeed the first two moments of $4/u-1$ under $3u^2\,du$ on $[0,1]$ are 5 and 37. These correspond to using (63) at $a=u/4$. All these slopes are finite at an interior pin. One can take the larger of the two nonnegative upper slopes enlarged to dominate the absolute ratios on the respective segments, then take $d$ sufficiently negative using the same bounds.

For a concrete case take the two-line reference with slopes $H=1/8$ in duration-four units and
$$
       1.9\le A\le2.1,\qquad 0.49\le p\le0.51,\qquad
       0.05\le z\le0.10,\qquad c=3/4 .                            \tag{65}
$$
Both orientations qualify. In unit child coordinates the first segment has slope $2\sqrt p H-z\sqrt q$, between 0 and 0.15. On the second segment the ratio of the signed ceiling to $1-t$ is
$$
       \frac{m}{\sqrt{1/t-p}+\sqrt q}-2Ap^{3/2}t,\qquad
                            m=2A\sqrt{pq}+z .
$$
This follows by subtracting the chord ending at the winning pin. It is nonnegative since $\sqrt{t(1-pt)}+\sqrt q\,t\le2\sqrt q$ by concavity and the derivative at one, and $m\ge4Ap^{3/2}\sqrt q$. For the latter use $A(2p-1)\le0.042$ when $p\ge1/2$. By (33) with $x=1-t$, the ratio is at most
$$
       z/(2\sqrt q)+A\sqrt p(q-pt)
                   \le 0.1/1.4+2.1\cdot0.715\cdot0.26<0.47 .
$$
Thus one may use $d=0$, $U=0.15$ and $W=0.47$. Here $\mathcal R<1.65$, $K>0.142$, $L_c>0.79$, $\sqrt{\pi/8}<0.627$ and $(1+15\cdot1.65^2/0.142)0.627/0.79<230$. The [rational test](../sim/cart/gate/test_witness_price.py) checks these scalar estimates with $3.14<\pi<22/7$ and the exponential series. This is a bound on the loss per unit logarithmic rate. The rate itself is unknown.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the swap accounting, projection and division steps of (63) in `WallStep.excursion_order`, `WallStep.excursion_project` and `WallStep.excursion_tent`. The swap identity for the colliding mass and the Cauchy–Schwarz estimates are hypotheses. The Gaussian calculations and ordered path argument are on paper.

## Raw price loss for a selected child

**Paper.** The raw shortfall in (19) can be reduced before dividing by the mass of the selected child. There is a second normalization when the parent reference itself already carries a line. Both comparisons use the exact unnormalized bridge measure. No human has read this and it has not had independent AI review.

### Only the largest prefix loss is needed

In a fixed orientation and at a fixed location let $g$ be the true to reference ratio of unnormalized densities in the child search. As in (19), use the same contact convention and a looser reference with the **same** contact types. Then $0\le g\le1$, and (2) makes it nonincreasing in height. Let $d_i$ be a uniform lower bound on the reference density times the conditional surplus over $\lambda$ in band $i$, including the band width. One may also multiply by the width of a location box if the eventual integral uses the average over that box. With the [atom convention](#using-the-cumulative-mass-at-both-edges) take
$$
 d_i=F_i(e_i-\lambda)_+-B_i(\lambda-e_i)_+,\qquad
 \eta_{\rm col}=\max_{0\le j\le n}\left(-\sum_{i=1}^j d_i\right). \tag{66}
$$
This is the original atom before the shift of (52). The actual contribution is at least $\sum_i d_i\bar g_i$ with unweighted strip averages $\bar g_i$. These averages decrease from at most one. They are a mixture of indicators of prefixes, including the empty prefix. Thus the contribution is at least $-\eta_{\rm col}$. Equivalently start a balance and a total loss at zero. Add each $d_i$ to the balance, adding any deficit to the total loss and resetting a negative balance to zero. The final loss equals (66) by induction. This is sharp under the order and the unit bound alone. Both tails pay at least $\lambda$ as in (19).

Add these losses over boxes and orientations with the same common multiplier as in (19). The result can replace $\eta_H$ there. This only improves that test, since the old estimate added every negative part. The balance belongs to a single price $\lambda$, so different slopes require separate balances. For example at contributions $(3,-2,-4,2)$ the upper loss becomes 3 instead of 6.

### When the parent has a remote line

At an interior signed pin use as parent reference the two straight quarter lines from (14). Fix the arm with fraction $p$, opposite fraction $q$, $U=4p-1$ and remote parent slope $H$ finite. Denote its weighted entrance coefficient in (14) by $F_H(g_z)$. In the child's duration-four coordinates use the convention of dividing by **twice** the gap at each contact as in (19). The raw mass of the exact reference child, keeping both the parent line and the signed ceiling, is
$$
                Z=\frac{\sqrt p\,F_H(g_z)}{4\sqrt U}.             \tag{67}
$$
Indeed write $Y$ for the child's duration-four centered bridge. The parent ordinate at its first quarter is $z\sqrt q/(2\sqrt p)+\sqrt p\,Y(1/p)$. The inherited line in the child has slope $h=\sqrt p H-z\sqrt q/2$ through time $1/p$. Reflection in that line gives the entrance factor
$$
       (h-pY(1/p))_+
       =\sqrt p\,(H-z\sqrt q/(2\sqrt p)-\sqrt p\,Y(1/p))_+ .
$$
The factor in parentheses on the right is the one used by the parent. The signed ceiling starts at this same junction and does not restrict the interior of the remote segment. At the new contact the conversion is the unchanged $1/(4\sqrt U)$ from (19). One may first take the remote contact limit at positive new gap, using the slope at that pin, and then take the new contact limit by (1). As a check, the mass of the reference with zero ceiling on the entire child is $1/8$ by reflection. Thus $8Z$ is the mass ratio used in (63).

For $p\ge1/3$ both contacts reach the child's outer quarters. Enclose each by an available line, preserving the contact type. Use the [two-line atoms](#averaging-the-two-line-prices) to compute (66), summing both orientations or doubling the one sum for equal labels. A valid lower price on the reference child is $\lambda-\eta/Z$ with this total loss and (67). Indeed conditioning on the actual signed pin gives exactly this reference child law when the parent has just the straight lines. Its upper tests tighten the chosen pair of enclosing lines. The pin payment and transmission bounds used in $\eta$ must hold for that child. In particular a straight inherited line of slope $h$ by itself needs a label at least $h+A_s/8$ if (32) requires curvature at child signal $A_s$. It does not automatically give (32) at label $h$. One may instead use weaker continuation prices without this correction.

Together with (64) this gives inputs to (56) in the two-line case. Use a uniform price for all tighter histories satisfying the parent reference tests, including the reference itself. Take the nonnegative part of the improvement over it from (67) for $h_j$ in (27). Extra parent constraints used only by the true law can also give a stronger uniform floor there. In that case compare the improved mean under the reference with that floor before taking the positive part. In a chord calculation a coefficient less than one on continuation multiplies the child improvement as well.

**Computer-assisted.** The [location calculation](../sim/cart/gate/location.cpp) uses (66) for the five prices of (19) at child lengths from 1.5, with the **free** parent normalization. Pressure mode retains the earlier sum of negative parts. It does not use (67) in the long-root table. The calculation awaits independent review. No human has read this.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) proves the finite lower bound in (66) in `WallStep.retained_prefix` from the order, initial bound and recursions, and the factor conversion in (67) in `WallStep.retained_remote` from the fraction and square root identity. The integral bounds, entrance conventions and numerical inputs remain outside Lean.

## A bound on each interval of winning locations

**Paper.** One calculation of the free bridge on a height band suffices to average both child prices for every inherited upper history. The price used at the winner may depend on the interval containing its location and on its height band. In particular, two children that are unusually cheap together only near a particular split need only be charged at the mass allowed there. This calculation is used in the [extension above length 12](cart-propagation.md#averaging-above-length-12). No human has read this and it has not had independent AI review.

### Averaging a whole band

Use the centered duration-four coordinates of (50). The free bridge is $Y$, the search runs over $-1\le x\le1$, $h(x)=\sqrt{1-x^2/4}$, $\psi=h-h^2$, and $A=\ell^{3/2}/4$. Write $X$ for the location of the signed winner and
$$
 T=\max_x (Y(x)-A\psi(x))/h(x).
$$
Thus $T$ is the maximum less $A$, its cap at $t$ is $C(x)=t h(x)+A\psi(x)$ and the winning noise is $z=T+A(1-h(X))$. Write $F_A(t)=\Pr(T\le t)$ for the free law, $f_{Aj}$ for its density in $t$ restricted to $X$ in interval $J_j$ of a fixed partition of the search. Endpoints can be ignored. Let $F_U,f_{Uj}$ denote the corresponding quantities under the inherited upper tests, including possible contacts as in (1).

For fixed $A$ and each interval the ratio $f_{Aj}(t)/F_A(t)$ has a nonincreasing version. Indeed in (50) use a continuous nonnegative weight $D\le1$ supported inside the interval. For the cap decreased by $\epsilon hD$, the survival ratio to the original cap is nondecreasing in $t$, by the concave translation argument there. More explicitly, extending $h$ linearly to zero at both bridge endpoints gives a concave shift. The Gaussian likelihood multiplier for raising either cap is decreasing in the ordinates. Its conditional mean is larger under the lower cap by association. Divide one minus the survival ratio by $\epsilon$. As $\epsilon$ decreases to zero these nonincreasing functions converge against compactly supported continuous test functions to the weighted density divided by $F_A$. This follows by integrating between the two maxima as in (50), using continuity and strict positivity of $F_A$. The distributional derivative of the limit is nonpositive. Increase $D$ to the interval indicator to get the assertion.

At height $a$ let $r_{Aj}$ be an upper bound on the limiting left average of that ratio. For $a<t<b$ the location comparison (12) and the preceding argument give, almost everywhere,
$$
               f_{Uj}(t)\le F_U(t) f_{Aj}(t)/F_A(t)
                          \le F_U(b)r_{Aj}.
$$
This needs no division by the selected mass.

It suffices to calculate at the two endpoints of a signal interval $[l,s]$. In fact for $A=(1-\theta)l+\theta s$, $0\le\theta\le1$, one may use
$$
       r_{Aj}=e^{0.08(s-l)^2/8}
              ((1-\theta)r_{lj}+\theta r_{sj}).                  \tag{68}
$$
To see this, translate by $-A\psi$, using the linear extensions in (51). For any fixed event on the translated path its probability multiplied by $\exp(A^2\|\psi'\|_2^2/2)$ is log convex by Hölder. Apply this to $X\in J_j$ and $T$ in a fixed interval, which become the same event at every signal after translation. Differentiate the interval masses at common Lebesgue points. The denominator $F_A(t)$ is log concave in $A$ by Gaussian log concavity on finite grids and a dense limit. Use $\|\psi'\|_2^2<0.08$ from (51), then weighted arithmetic over geometric means. This gives (68) by averaging on the left of $a$.

Let $v$ be a lower mean through $a$ and $d_j$ a lower conditional mean of the whole score given each signed pin in the band and interval $j$. The latter may combine the split charge with both conditional child means. The following is a lower mean through $b$:
$$
 v-(b-a)e^{0.08(s-l)^2/8}
       \max_{B\in\{l,s\}}\sum_j r_{Bj}(v-d_j)_+.                \tag{69}
$$
Indeed the shortfall from $v$ across the band is at most $\sum_j(v-d_j)_+\int_a^b f_{Uj}$. Apply the bound above. The interpolation weights are the same for every location, so the maximum is taken **after** summation. One may subdivide the height band, using the same upper ratios for each part. Zero is always another candidate for a nonnegative score.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the common mixture in `WallStep.flux_mix` and the integrated loss calculation in `WallStep.flux_band`. The mass bounds, price hypotheses and Gaussian comparisons are outside Lean.

### A single marked segment

**Paper.** To compute $r_{Aj}$ suppose $0\le C''\le K$ at height $a$ on the search. Use a polygon through the values of $C$ at the partition knots. Write $d$ for the common segment duration, $y,y'$ for the bridge values at its ends and $g,g'$ for their gaps below the polygon. Only nonnegative gaps occur. Write $\phi_d$ for a centered Gaussian density of variance $d$. In the ordinary integral for the polygon use transition
$$
              \phi_d(y'-y)(1-e^{-2gg'/d}).
$$
At the one segment $J_j$ instead use
$$
       (\max_{J_j}h)\,\phi_d(y'-y)e^{-2gg'/d}
              \frac{2(g+g')}{d}\exp\{Kd(g+g')/2\}.               \tag{70}
$$
Use standard normal densities at both outer knots and divide the whole integral by $\phi_4(0)$. Divide by a lower bound for $F_A(a)$ to obtain $r_{Aj}$. This argument has not had independent AI review. No human has read this.

For the proof bound the probability of $a-\epsilon<T\le a$ with the winner in $J_j$. Keep only the upper cap and the condition that at some point of the marked segment the gap to it is less than $\epsilon\max_{J_j}h$. Replace the unmarked caps by their higher chords. On the marked segment let $\delta$ be the chord minus $C$, zero at both ends. Given the knot ordinates the remaining noise here is an ordinary bridge $B$ of duration $d$. Adding $\delta$ to it changes the test to one against the chord. The density of the translated bridge relative to $B$ at path $b$ is
$$
          \exp\left(\int C''(u)b(u)\,du-\|\delta'\|_2^2/2\right)
          \le\exp\{Kd(g+g')/2\}
$$
on the translated event, since $b$ lies below the interpolation of $g,g'$. This uses integration by parts in the Gaussian translation formula. Under ordinary bridging, the probability to pass the chord but come within $w=\epsilon\max_{J_j}h$ is
$$
          e^{-2(g-w)_+(g'-w)_+/d}-e^{-2gg'/d}.
$$
Divide by $\epsilon$ and pass to the limit to obtain (70). The quotient before the density change is bounded by $2(g+g')/d$, and all exponential moments of the knot ordinates are finite. This proves the left-average estimate since $F_A$ is positive and continuous. A lower bound for that denominator uses the same polygon shifted down throughout by $Kd^2/8$, by the interpolation remainder. After translating the integration variables this only changes the two outer normal factors.

### Error bounds for the marked integral

**Computer-assisted.** The [implementation](../sim/cart/gate/height_flux.h) uses $d=1/24$, integer $10\le A\le42$, and $a=k/16$ for $-56\le k<32$. There are 24 intervals on each side, with the two orientations using the same free bound. At these parameters
$$
       0\le C''=A/2-(A+a)/(4h^3)\le K=(A-a)/4,
       \qquad Kd/2<0.24 .
$$
For the first inequality use $h^3\ge(3/4)^{3/2}>0.649$. All roof knots are between $-4$ and 7 and adjacent rises have absolute value below 0.55, checked with slack by the formula for $C$ or its derivative. Compute the forward and backward integrals from the two outer knots, using symmetry, and insert (70) between them at each possible segment. Use the same quadrature nodes for the shifted denominator and multiply the two identical halves at the middle. The ratios rounded up in units of $10^{-8}$ are the inputs to (69). The numerical estimates have not had independent AI review. No human has read this.

Truncate knot values below $-9$, simply dropping positive terms in the denominator. For the numerator bound the multiplier on the ordinary free transition by $960\exp(0.3(14-y-y'))$, using $s\le20\exp(0.06s)$ at $s=g+g'$. In the free bridge every ordinate has variance at most one, so tilting by $-0.3(y+y')$ shifts any knot by at most 0.6. The omitted mass is at most $49\cdot960 e^{4.38}\overline\Phi(8.4)<10^{-10}$ by Mills' inequality.

Use the [22-point rule and ellipse analysis](#enclosures-for-the-height-calculation). At either neighboring knot in step deviation units choose panel width $w$ with $0.40w^2+0.90Lw<4.81$, where $L$ bounds both incident absolute rises in those units. The code adds 0.001 to the measured $L$. On the ellipse of parameter 3.5 write $e$ for the real overshoot in these units and $v$ for the imaginary displacement. Thus $2e^2+v^2/2+2Le\le4.81$ since $e\le0.447w$ times the absolute cosine and $|v|\le0.804w$ times the absolute sine. The scaled ordinary kernel has modulus below 100 by the reflection bound above. This bound includes either outer unit Gaussian.

For (70) take $s=g+g'$ complex by continuing one ordinate, and write $D$ for the absolute rise in physical ordinate units. With $u=\Re s-D$ the scaled reflected Gaussian is bounded by
$$
       \phi(0)\exp(-u^2/(2d)+2Le+v^2/2).
$$
Indeed on completing the square use $|\Re(g-g')|\le\Re s+2\sqrt d\, e$. Here $D<0.55$, $|\Im s|<0.58$ and
$$
    |s|\exp((Kd/2)\Re s-u^2/(2d))
        \le 1.16(|u|+1.13)e^{-u^2/(4d)}
        <1.61e^{-u^2/(8d)}.
$$
For the last inequality use $\sup |u|e^{-u^2/(8d)}=2\sqrt{d/e_{\rm nat}}$ with $e_{\rm nat}=\exp(1)$. Thus the marked scaled kernel has modulus below 4000. Its unscaled real integral in either argument is below 160 by the last Gaussian bound.

For clarity, replacing integrals by quadratures from left to right, the preceding mass is below 2 before encountering the marked transition. One Gaussian step has integral at most one and quadrature error at most $80\cdot 6.45\cdot10^{-24}\cdot100$, where 80 bounds the integration range in step units. After the marked transition the preceding mass is below 330 by the same argument with the marked bound at one step. Remaining exact integrations have mass at most 160 if the mark is still to come and at most one otherwise, using the outer density bounded by one. A mark incident on the current knot costs a factor 40 in the kernel bound instead. Thus the total replacement error is at most
$$
       5.02\cdot49\cdot80^2\cdot6.45\,10^{-24}
                      \cdot100^2\cdot330<10^{-10}.
$$
Here $5.02$ bounds the reciprocal return density. The factor $80^2$ integrates the current variable and the next one, so that the uniform estimate can use both incident kernels.

Use the same binary64 convention as for the [location table](#numerical-allowances). Take $1.12\cdot10^{-16}$ per rounding. In $h$ the error in $i/24$ is below $2.25\cdot10^{-16}$ including the step rounding. Squaring, multiplying by $1/4$, subtracting from one and taking the root gives error below $3\cdot10^{-16}$ in $h$. The derivative of $(A+a)h-Ah^2$ in $h$ has magnitude below 46. With exact $A+a$, the product, square and subtraction errors add at most $(45+2\cdot43+8)\cdot1.12\cdot10^{-16}$. Thus each roof error is below $3\cdot10^{-14}$.

Keep each computed panel count fixed in the exact calculation. A node is $-9+(C+9)w$ for a fraction $w$ of the whole range. The roof error enters the node with coefficient $w$ and its gap with coefficient $1-w$. The remaining error in either quantity is below $1.5\cdot10^{-14}$, using six roundings on magnitudes at most 16 after propagation and the [tabulated node error](../sim/cart/two/README.md) below $10^{-15}$ on a panel of width below one. Hence the absolute gap error is below $5\cdot10^{-14}$. The argument $48gg'$ changes by at most $48\cdot32\cdot5\cdot10^{-14}+4\cdot10^{-12}$ including product rounding. For $12(y-y')^2$ the bound is below $5\cdot10^{-11}$. With the error of `falloff` below $3\cdot10^{-12}$ this suffices for the additive $10^{-10}$ on both exponentials, also at the shifted outer Gaussian. Use $10^{-8}$ for the ordinary passage factor. The positive exponential uses reciprocal `falloff` with argument below 4 and relative allowance $10^{-8}$. The sum of gaps has additive allowance $10^{-10}$. The $10^{-10}$ relative allowance on weights covers each dot product of at most 1024 terms and initial weight errors below $10^{-12}$ relative. Use $10^{-9}$ relative on the final products including the factor $\max h$, a subtraction of $10^{-9}$ on the lower mass and addition of $10^{-8}$ on the upper, then add $10^{-5}$ in output units before upward rounding. The program checks that the lower mass exceeds $10^{-6}$ and each ratio is below 20.

## Squared noise at a winning cut

**Paper.** At the first split of a fresh interval of any positive length, the expected squared noise is **strictly greater than one**, for either signed or absolute maximization. For the signed winner the comparison with a fixed split survives a particular truncation that can be paid even under perfect pruning. Both results use continuous cuts. The proof has not had independent AI review. No human has read this.

### Three competing directions

Start with arbitrary unit vectors $e_i$ in a finite dimensional space, real offsets $s_i$, $Z_i=e_i\cdot G$ for a standard Gaussian vector $G$, and positive weights $p_i$ proportional to $\exp(\beta(s_i+Z_i))$, $\beta>0$, on a nonempty finite menu. Write $d_{ij}=1-e_i\cdot e_j$. Let $T_{ijk}$ be the determinant of the Gram matrix of $e_j-e_i,e_k-e_i$. Then
$$
 E\sum_i p_i(Z_i^2-1)=
 \frac{\beta^2}{3}E\sum_{ijk}p_ip_jp_k T_{ijk}\ \ge 0 .             \tag{71}
$$
Indeed Gaussian integration by parts twice replaces $p_i(Z_i^2-1)$ in expectation by $\partial_{e_i}^2p_i$. The first derivative is $\beta p_i\sum_j p_jd_{ij}$, and the second is
$$
 \beta^2p_i\left[2\Big(\sum_jp_jd_{ij}\Big)^2-\sum_jp_jd_{ij}^2\right].
$$
Expand the square and insert $\sum_kp_k=1$ in the last sum. Adding the three cyclic versions gives exactly $T_{ijk}=4d_{ij}d_{ik}-(d_{ij}+d_{ik}-d_{jk})^2$ as coefficient. Taking $\beta$ to infinity gives expected squared noise at least one at a unique winner. Duplicate identical scores can be merged. With just two choices the expectation is exactly one.

For CART take the signed scores $D(t)=s(t)+Z(t)$ in [the pin law](#the-measure-at-the-winning-cut), $s=\ell r/2$, $Z=W/r$. For absolute maximization add the negatives, reversing both directions and offsets. Take equally spaced menus on $J$ to the continuum **first** in (71). The weights become probability measures with densities proportional to $\exp(\beta D)$ against Lebesgue measure, using both signs in the absolute case. All inner products are continuous covariance functions on this disjoint union. The determinant is bounded, and the supremum of $Z^2$ is integrable. As $\beta$ tends to infinity these probability measures concentrate at the unique maximizer almost surely. Uniqueness follows also by conditioning on separating ordinates and using the atomless maximum and minimum on each subinterval, by reflection and absolute continuity across smooth boundaries. Separated extrema are handled by a countable collection of such intervals.

Here the right side of (71) stays bounded away from zero. Choose three smooth functions $h_j$ supported in disjoint closed subintervals interior to $J$, valued in $[0,1]$ and each equal to one on an interval of positive length. Write
$$
 D(t)=D_0(t)+\sum_{j=1}^3 b_j h_j(t).
$$
The $b_j$ are independent centered normals of positive variance, independent of $D_0$. This follows by projecting the bridge onto the orthogonal Cameron–Martin functions $r h_j$, with squared norms $\int ((r h_j)')^2$. Restrict to $\sup_J|D_0|\le H$ for some fixed $H\ge1$ giving positive probability. Use the positive sign only in the three sets $E_j=\{h_j\ge1/2\}$. For any triple with one point in each set, $T$ has a positive uniform lower bound by compactness and nonsingularity of the three interior bridge ordinates.

Let $L_j(b)$ be $\beta^{-1}$ times the logarithm of the integral of $\exp(\beta(D_0+b h_j))$ over $E_j$. Its derivative is in $[1/2,1]$. For large $\beta$, $|L_j(b)-b|\le H+1$ for $b\ge0$ by the plateau of $h_j$. Set $M=10(H+1)$. Use $b_j\in[0,M+H+4]$, require $L_1\in[M,M+1]$, and then $L_j\in[L_1,L_1+1/\beta]$ for $j=2,3$. The conditional probability is at least $c/\beta^2$ with $c>0$ independent of the residual on this event, by the derivative bound and the positive minimum normal densities on the fixed interval. Outside these three sets all scores, including any negative copies, are bounded above by $H+(M+H+4)/2<M$. Each set has probability bounded below under the exponential weights on this event. This proves strictness by (71).

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the cyclic summation in (71) in `WallStep.soft_area`, given symmetry and normalization. The differentiation, Gram interpretation and limiting arguments are on paper.

### A capped payment on the signed tree

**Paper.** Put $A=\ell^{3/2}/4$, $k=A/\sqrt6$, $q(z)=\min(z^2,k^2)$. With $X$ the signed winner and $N$ standard normal,
$$
 E q(Z(X))\ \ge\ c=E q(N).                                      \tag{72}
$$
This holds for **any nonempty finite menu** of middle-half locations and for the whole middle half of a fresh block. It gives a local price in the actual pruning lower bound. Indeed in the [signed recursion](cart-signed.md#1-follow-the-signed-winner-even-when-cart-disagrees), on agreement the available payment above the two child costs is at least $\min(G,Z(X)^2)$ with $G\ge3A^2/4$. On negative disagreement it is at least $G-7A^2/12\ge k^2$. The expectation of the two child costs must still use their selected laws.

To prove (72) let $\phi$ be the standard normal density and define
$$
 g(z)=\phi(z)^{-1}\int_z^\infty(q(t)-c)\phi(t)\,dt .
$$
It is odd, nonnegative for positive arguments by centering and monotonicity, and $zg-g'=q-c$. It increases on $[0,k/3]$. Indeed for $k\le2$,
$c/k^2\ge E\min(N^2,4)/4\ge(1-4\phi(2))/4>1/9$, giving $g'\ge c-z^2$ there. For $k\ge2$ and $0\le z\le k/3$ use
$$
 g(z)=z-(1-c)\int_0^z e^{(z^2-t^2)/2}\,dt,\qquad 1-c\le2k\phi(k).
$$
The subtracted derivative is at most $2k\phi(k)(1+k^2/9)e^{k^2/18}<1$, decreasing for $k\ge2$ by logarithmic differentiation. The signal spread $(1-\sqrt{3}/2)A$ is less than $k/3$.

Integrate $q(Z_i)-c$ over each winning cell in Gaussian space. The integrand including density is minus the divergence of $\phi_G e_i g(Z_i)$ where $\phi_G$ is the full Gaussian density. Boundary terms at infinity vanish. On the common face of two winners $i,j$ their contributions add to
$$
 \tfrac12\|e_i-e_j\| \{g(Z_i)+g(Z_j)\}
$$
times Gaussian surface measure. Higher ties have codimension at least two for distinct bridge sites. On the tie plane write $Z_i=u+a,Z_j=u-a$ with $2a=s_j-s_i$. The expression in braces is odd in $u$ and nonnegative for $u\ge0$. When the two arguments straddle zero this follows from monotonicity on $[0,2|a|]$. Under Gaussian surface measure $u$ is centered normal, since the sum direction is perpendicular to the difference. Conditional on the difference, increasing $u$ by one with the remaining orthogonal component fixed raises $Z_h$ by
$$
 \frac{\rho_{ih}+\rho_{jh}}{1+\rho_{ij}}\le1,\qquad
 \rho_{ij}=e_i\cdot e_j .
$$
Indeed $\rho_{ij}=\exp(-|\operatorname{logit}(t_i/\ell)-\operatorname{logit}(t_j/\ell)|/2)$, so $\rho_{ih}\rho_{jh}\le\rho_{ij}$ and $(1-\rho_{ih})(1-\rho_{jh})\ge0$. Hence the face condition that all other scores lose is increasing in $u$. Integrating the odd term against this condition gives a nonnegative answer. Sum over the faces and take dense menus by bounded convergence. The proof has not had independent AI review. No human has read this.

The same proof gives $\Pr(|Z(X)|>t)\ge\Pr(|N|>t)$ for $t$ at least the signal spread. Use $q(z)=1_{\{|z|>t\}}$ and the corresponding continuous $g$, increasing on $[0,t]$ by its differential equation. For the continuum limit use the density (1).

### Where an earlier cut enters

**Paper.** For a finite menu under additional upper tests $U$, an exact version of (71) subtracts
$$
 \sum_b\eta_b E_{U,b}\sum_i p_i(n_b\cdot e_i)
       \left(Z_i+\beta\sum_jp_jd_{ij}\right)                    \tag{73}
$$
from the right side, with both expectations in (71) taken under $U$. Here $U$ is a polyhedron of positive Gaussian mass, $n_b$ the outward unit normal of a facet, $\eta_b$ its Gaussian surface mass divided by the mass of $U$, and $E_{U,b}$ expectation under normalized Gaussian surface measure there. Integrate $\partial_{e_i}(\phi_G(p_i Z_i+\partial_{e_i}p_i))$ over $U$, where $\phi_G$ denotes the full standard density. This proves the formula. In the proof of (72) the extra conditions can cut off the **upper** end of the interval in $u$, as well as contributing their own facets. Neither fresh comparison is asserted after selection. The proof has not had independent AI review. No human has read this.

## Transferring a constraint to both children

**Paper.** One can charge the effect of all earlier upper tests to an expected linear functional of the path. At the signed winner this charge can finance **two** new charges, one under each selected child law. The transfer below works with zero initial charge on a fresh root. A nonzero initial charge at a selected node must be accounted for. No human has read this and the proof has not had independent AI review.

### The transfer inequality

For a continuous piecewise smooth profile $w$ vanishing at both ends, with derivative of bounded variation, put
$$
 S_w(W)=-\int W\,dw',\qquad B_U(w)=-E_U S_w(W).
$$
This is the bridge Gaussian linear functional with covariance $w(y)$ against $W(y)$. On a finite family of upper tests $W(y)\le U(y)$, $B_U(w)$ is the sum over tests of $w(y)$ times the derivative of log passage probability in that height. Merge coincident tests first. This follows from Gaussian translation or the divergence theorem, since the outward normal component for an upper test is $w(y)/r(y)$. In particular $B_U(w)\ge0$ if $w\ge0$ and $B_\varnothing(w)=0$. Call $B_U(w)$ the pressure of the tests for this profile. Positivity passes to continuous tests by approximation.

At signed winner $x$ write $z=Z(x)$ and decompose $W=\lambda_x z+W_l+W_r$ with zero extension of the two chord-subtracted children. On an arm of length $p\ell$, $\lambda_x(y)$ is $r(x)$ times the fraction of the way from its remote endpoint to $x$. It is the covariance with $Z(x)$. Put $\Gamma_x(y)=r(y)-\lambda_x(y)$. Choose $a=a(x,z)$ and child profiles $w_j$ depending on the pin, writing $u=w_l+w_r$. It suffices to have
$$
 w\ge a\lambda_x+u\quad\text{everywhere},\qquad
 u\le a\Gamma_x\quad\text{on }J .                               \tag{74}
$$
Then for the actual conditional child laws $\mu_j$ given the signed pin under $U$,
$$
 B_U(w)\ \ge\
 E_U\left[a_z-za+\sum_{j=l,r} B_{\mu_j}(w_j)\right].             \tag{75}
$$
Use a nonempty finite menu, with finitely many inherited tests, or the continuous search and [incoming laws of (1)](#the-measure-at-the-winning-cut). It suffices here to take $a$ bounded and continuous, piecewise continuously differentiable in $z$ with bounded derivative, discontinuities of $a_z$ confined to finitely many fixed heights in $z$, and $w_j'$ of uniformly bounded variation with $dw_j'$ weakly continuous in the pin after rescaling to the closed unit interval, taking derivatives from inside at each end. Require $a_z$ continuous in both variables off its exceptional heights.

**Proof.** In a Gaussian representation on a finite grid integrate the divergence, including Gaussian density, of the bridge direction
$$
                         w-a\lambda_x-u
$$
separately on each winning cell intersected with the old tests. Profiles denote Cameron–Martin directions, so their effect on an ordinate is evaluation there. One can use the span of the grid evaluations, the parent profile and the fixed child profiles with pin-dependent scalar coefficients. More generally project a child profile onto the span of evaluations for each fixed winner, which replaces its linear functional by its conditional expectation on the grid. The residual direction $u$ is orthogonal to $Z(x)$ since $u(x)=0$. Within a winning cell its dependence on $z$ therefore contributes no ordinary divergence. Equivalently integrate first along the residual coordinates at fixed $z$, then the scalar component along $Z(x)$. This argument needs no derivatives of $u$ with respect to $z$. The total integral divided by the probability of $U$ is
$$
 B_U(w)-E_U[a_z-za]+E_U\sum_j S_{w_j}(W_j).
$$
Here $\lambda_x$ is the unit direction for $Z(x)$. Each child profile is orthogonal to the parent chord direction. Projecting onto the grid preserves the integrated identity by conditioning at $x$. Boundary terms at infinity vanish. On an old facet the flux is nonnegative by the first part of (74). At a tie with $y$ the outward functional is the increase of $D(y)-D(x)$ divided by a positive norm. Contributions from $w$ cancel between the two cells. The other directions on the $x$ side increase this difference by
$$
                   (a\Gamma_x(y)-u(y))/r(y)\ge0 .
$$
The other side has the same sign. Distinct time evaluations are nonsingular, so remaining intersections have zero surface mass. This proves (75).

For continuous tests of positive probability take dense grids, including all domain edges. Rewrite the last term in (75) as the expectation of the negative sum of the two path functionals, without taking conditional limits. The maximizers converge by continuity and uniqueness, and (1) excludes exceptional $z$. The profile conditions give convergence of the path functionals with a constant times the bridge supremum as dominator. At incoming contacts first give each touching test positive slack, then take it down to zero. On disjoint initial collars the [entrance calculation](cart-contact.md#3-deriving-the-entrance-weight) gives weak convergence on paths with uniformly bounded second moments of the supremum. In detail, rescale the gap on a collar as the norm of a three-dimensional bridge between vectors of the prescribed lengths, mixing over the final direction with Gaussian transition weights. The starting vector tends to zero uniformly in that direction. The linear exponential tilt in the norm and finishing gap, after division of the kernel by the starting gap, has the integrable Gaussian bound used in (1), also with any fixed polynomial in the supremum. The remaining ordinary bridge segments converge off the null touching events as in (1). Lifting the walls rather than lowering the initial pins only changes the intervening endpoint ordinates by the slack. This passes the integrated inequality to contacts. Disintegrating now gives (75) under the conditional laws in (1).

### A profile for all winning locations

Put $H_\ell=r$ on $J$, continued linearly to zero at both endpoints. For $x\in J$, $\lambda_x\le H_\ell$ by concavity and the two chords. Let
$$
 \theta_p=\sqrt{1+3q}-\sqrt{3q},\qquad q=1-p .
$$
On an arm of fraction $p$, in its own coordinates,
$$
 \theta_p H_{p\ell}\le\Gamma_x,\qquad
 \lambda_x+\theta_p H_{p\ell}\le1.61 H_\ell .                    \tag{76}
$$
Indeed write $y$ for the fraction of the arm measured **away from the winner**. Then
$$
 \Gamma_x/\sqrt{p\ell}=
 \frac{y}{\sqrt{q+y/(1-y)}+\sqrt q}.
$$
Up to $y=1/4$ its ratio to $\sqrt3 y$ decreases. Thereafter divide by $\sqrt{y(1-y)}$ instead, giving the increasing expression $\sqrt{1+q(1-y)/y}-\sqrt{q(1-y)/y}$. The minimum is $\theta_p$ and $H$ never exceeds the radius. For the second inequality use $H_{p\ell}\le H_\ell/\sqrt p$. On $J$ this follows by the radius comparison, and outside $J$ by comparing slopes from the remote endpoint. Finally $\sqrt p/\theta_p=\sqrt{p(4-3p)}+\sqrt{3p(1-p)}$ is concave and exceeds $1/0.61$ at both endpoints of $[1/4,3/4]$.

Thus for $0\le a\le2$ one can take $w=3.22 H_\ell$ and on each arm $w_j=\theta_p a H_{p\ell}$. With **no** further child profiles the single-split version only needs $w=b_* H_\ell$ for $0\le a\le b_*$.

### A certificate for three payments

**Computer-assisted.** Let $Q(z)=\min(z^2,25/4)$. Sum this function of signed winning noise at a node and its two signed children, denoting the sum by $D_3$. In raw cost units,
$$
 E_U D_3+3.22 B_U(H_\ell)\ \ge\
 \begin{cases}
  1.26&\text{at any length},\\
  1.40&\text{at lengths at least }384 .
 \end{cases}                                                     \tag{77}
$$
The first row also works with any fixed nonempty finite menus (the child menus may depend on the first cut). The second uses continuous monitoring. No human has read this and there has been no independent AI review.

For $\ell\ge34$ one can pay $D_3$ **and keep all four signed grandchildren** in the perfect pruning lower bound, since at all three nodes length $s$ satisfies $s^3/96\ge25/4$ as required in (72). From length 21 one can pay $D_3$ alone. Each child then has bias gain at least $3(21/4)^3/64>25/4$ and a negative winner has squared noise at least this large. At the parent the [signed recursion](cart-signed.md#1-follow-the-signed-winner-even-when-cart-disagrees) still pays above both child costs. The first row below length 21 is just a statement about the three noises.

Here is the numerical certificate. A bounded nonnegative piecewise affine function $b$ with peak $u$ proves the single-node lower price $c$ for $E_U Q+B_U(u H)$ whenever $Q(z)+b'(z)-zb(z)\ge c$ off the knots, by (75). Larger budgets work by positivity. Write $C(u)$ for the largest certified price available at that budget. For the second row include the [uniform price 0.325](cart-barrier.md#a-common-cap-at-the-actual-midpoint) for each child, which has length at least 96. Its layer test is valid for $Q$ since failure below $r^2$ for $r\le7/4$ requires $|z|<r$ at the signed winner. A parent function $0\le a\le2$ suffices for target $v$ if for all $1/4\le p\le1/2$,
$$
 Q(z)+a'(z)-za(z)+C(\theta_p a(z))+C(\theta_{1-p}a(z))\ge v .    \tag{78}
$$
Use (75) and (76), pricing each child conditionally before averaging. There is no assumption that a child has the free law.

Run the [integer test](../sim/cart/gate/test_cut_pressure.py) with `python3 -B oracle/sim/cart/gate/test_cut_pressure.py`. On $[-2,4]$ take step $1/500$ and levels in billionths, with zero continuation at both ends. For each single-node target $j/250$, $0\le j\le169$, start at zero and round the next ordinate up to give the required price throughout that segment. Use the smaller endpoint square capped at $25/4$, constant slope and upper bound for $za$ given by the larger product of the **right** abscissa with either ordinate. All segment inequalities are checked after construction. The child prices use the smaller endpoint budget over the segment and the worse fraction in each arm separately on each of sixteen intervals of width $1/64$. The test verifies the lower bounds on $\theta$ by squaring. For the two targets the parent peaks in billionths are 1994141175 and 1997246167. Both end ordinates are zero and $Q\ge4$ outside the grid.

The initial pressure vanishes at the fresh root. Repeating (77) on selected nodes without debiting their pressures would be unjustified. The [frontier inequality](#one-allowance-for-an-entire-selected-frontier) bounds the extra cost for simultaneous child profiles at $a=0$.

## Pricing a change in the mean path

**Paper.** A decrease in parent height pays directly for the change in a child's expected bridge ordinate, even with the remote reference line present. This improves the cost of detecting tests before the end of that line. The proof has not had independent AI review. No human has read this.

### A tilt at a signed pin

Use unit child coordinates as in [the moving pin comparison](#the-comparison), $t$ running from the remote endpoint to the winner. Write $U$ for all older constraints, $V$ for those kept in the parent reference. On the arm let $\mu$ use $U$, $\nu$ use $V$, both with the exact new signed ceiling. Write $R_j$ for their kernel ratio before normalizing to probability laws, and $Y$ for the chord-subtracted child bridge divided by the square root of its length. At fixed child fraction $p$ let $q=1-p$ and $\lambda(t)=t\sqrt q$. A decrease $\delta$ in winning height raises the old bounds by $\delta\lambda$ and lowers the new ceiling by $\delta\Gamma$ where $\Gamma\ge0$, both in these units. This is the chord change in (74) after rescaling.

Take a profile $w$ as in (74), satisfying $w\le\lambda$ on $U$, $w\ge\lambda$ on $V$ and $w\ge-\Gamma$ on the new ceiling, each on its own domain. In particular take equality on old domains common to both histories. At a strict pin of positive density and $\delta>0$,
$$
 \frac{E_\mu e^{-\delta S_w(Y)}}{E_\nu e^{-\delta S_w(Y)}}
                  \ \le\ \frac{R_j(m-\delta)}{R_j(m)} .          \tag{79}
$$
First use common positive inward gaps. Gaussian translation shows that the left side times the original ratio is the ratio of kernel masses with **all** ceilings raised by $\delta w$ in each kernel. The Gaussian normalization and any interpolation of the common gaps cancel. This ratio is the chance of passing the shifted $U$ under the shifted reference, since its extra tests are imposed together with $V$ and the new ceiling. At the lower height the reference constraints are tighter and the required extra tests are looser. Association proves the order. Take entrance limits by (1) and the exponential bounds there, multiplying by the ratio of the outer normalization factors when needed. This argument uses $U$ as extra tests in addition to the shared $V$ even if some shared tests are redundant. It allows $V$ empty.

In particular at any point of differentiability with $\rho_j=-(\log R_j)'$,
$$
      B_\mu(w)-B_\nu(w)\le\rho_j,\qquad
      E_\nu Y_c-E_\mu Y_c\le \frac{1-c}{\sqrt q}\rho_j .         \tag{80}
$$
For the second inequality use $w(t)=\sqrt q\min(t,c(1-t)/(1-c))$, provided the reference old tests all end by $c<1$. Here $S_w=\sqrt q\,Y_c/(1-c)$. The bound holds at their very last time as well.

### Detecting a restriction earlier on the arm

In the [line setting of (59)](#child-laws-with-a-line-already-present), keep $0<a<c$ and $r<c<1$. Write $\Delta_a$ for total variation on $[a,1]$. For any threshold $u$ with $B_1=-\operatorname{Cov}_\nu(1_{\{Y_a\le u\}},Y_c)>0$,
$$
 \Delta_a\le
    \left(\frac{1-c}{\sqrt q\, B_1}+\frac{\sqrt{\pi/8}}{L_c}\right)\rho_j,
 \qquad L_c=\frac{\sqrt q(c-r)}{(1-r)\sqrt{c(1-c)}} .             \tag{81}
$$
Indeed use $W_t=E_\nu[Y_c\mid Y_t]-E_\nu Y_c$ in [the detection argument](#detecting-earlier-tests-by-one-later-ordinate). This is an increasing function of the ordinate and a martingale up to $c$. Each expected negative part is at least $B_1$, by testing first at $a$ and using Jensen. For a box $E$ of probability $z$ from $a$ through $c$, a test cutting $W_t$ off at or below $B_1z$ gives $E_\nu Y_c-E_\nu[Y_c\mid E]\ge B_1(1-z)$ by the negative part and association. Otherwise every first violation has conditional centered mean at least $B_1z$, giving the same conclusion. Integrate over levels of the earlier pass factor as in (60). The distance caused by extra tests through $c$ is at most $(E_\nu Y_c-E_\mu Y_c)/B_1$, since subsequent upper tests can only decrease the mean further. The remaining distance is at most $\Delta_c$ by the same conditioning argument as in (59). Apply (80) and take the derivative limit of the first bound in (59). The integrability needed for this unbounded final variable follows from the collar estimates in (1).

### A mixed covariance for two excursions

Use the nonnegative ceiling case $d=0$ of [the ordered copies argument](#ordered-copies), $u=-\sqrt3\,\sigma_a$ and $\rho^2=a(1-c)/(c(1-a))$. If $\rho^2\le2/5$, then
$$
 B_1\ge\frac{\sigma_c K_1\rho^2}{\mathcal R^2},\qquad
                   K_1=\frac{2\sqrt3}{\pi e^{3/2}} .             \tag{82}
$$
Indeed integrate the covariance of the two lower threshold indicators over the second threshold on the real line. The integral equals $B_1$ by truncation. For each threshold, the swap argument lets us strengthen the two ceilings to zero at cost $\mathcal R^2$. We need only bound the corresponding covariance between $1_{\{X\ge\sqrt3\}}$ and $Y$ for standardized excursion radii $X,Y$, multiplying the answer by $\sigma_c$.

The radii are norms of standard three-dimensional Gaussian vectors of cross covariance $\rho I$. Write $Q(x)=\Pr(X\ge x)$ and use
$$
 Y=\frac1{2\sqrt\pi}\int_0^\infty(1-e^{-tY^2})t^{-3/2}\,dt .
$$
Tilting by $e^{-tY^2}$ has normalizer $(1+2t)^{-3/2}$ and leaves the first vector centered isotropic with coordinate variance $1-v$ where $v=2t\rho^2/(1+2t)$. Thus the covariance integral has factor
$$
 (1+2t)^{-3/2}\big[Q(\sqrt3)-Q(\sqrt{3/(1-v)})\big].
$$
Fubini applies to the original differences by the finite radial mean. The derivative of the bracket is $\sqrt{2/\pi}\,3^{3/2}(1-v)^{-5/2}e^{-3/(2(1-v))}/2$, nondecreasing through $2/5$. Use its value at zero times $v$ for the bracket. The remaining integral after extracting $\rho^2$ is $\int_0^\infty t^{-1/2}(1+2t)^{-5/2}\,dt/\sqrt\pi=4/(3\sqrt{2\pi})$, giving (82).

In (62) use $a=u/4$ with integration variable $0<u<1$. If $c\ge1/2$, the condition on $\rho$ holds throughout. Integrating (81) with (82) therefore permits
$$
  \gamma_j=b\left(\frac{\sqrt{\pi/8}}{L_c}+
            \frac{5\mathcal R^2}{K_1\sqrt q}\sqrt{\frac c{1-c}}\right).
                                                                    \tag{83}
$$
The factor 5 is again the integral of $4/u-1$ under $3u^2\,du$.

### Two separated line tests

**Computer-assisted.** On the same parameter box (65), one may use **$\gamma_j=71b$** for either arm in (27). Only the auxiliary detection time changes, to $c=11/20$. This is a bound per unit logarithmic rate. It does not bound how frequently such rates occur. The proof has not had independent AI review. No human has read this.

For a sharper $\mathcal R$, keep the reference line of slope $U=2\sqrt p/8-z\sqrt q$ through $r=1/(4p)$ and an upper line of slope $W$ from the winner back through $t=16/25$. Drop tests between them. Use for $W$ the ratio of the signed ceiling to $1-t$ displayed after (65) at this $t$. That ratio is decreasing on $[16/25,1]$. Indeed the derivative of its positive term at $s$ is
$$
 \frac{m}{2\sqrt s\sqrt{1-ps}(\sqrt{1-ps}+\sqrt{qs})^2}
                    <2Ap^{3/2}.
$$
Bound $m$ by 2.2, the first two roots below by 0.8 and 0.7, and the sum of roots below by 1.38 using concavity and the two endpoints.

Let $a=Ur/\sigma_r$, $b'=W(1-t)/\sigma_t$ and $h=\sqrt{r(1-t)/(t(1-r))}$. By pinned reflection a valid upper ratio is
$$
       \frac2h E[(a-X)_+(b'-Y)_+]                              \tag{84}
$$
for standard scalar normals with correlation $h$. Indeed the two entrance factors after dropping the gap are $2(Ur-Y_r)_+/r$ and $2(W(1-t)-Y_t)_+/(1-t)$ in bridge notation. The zero-ceiling entrance factor on the full unit interval is 2.

Write $k=\sqrt{1-h^2}$, $g=1-\arccos(h)/\pi$ and $d=1/\sqrt{2\pi}$. The quantity in (84) is at most
$$
 \frac{k/\pi+h g+(1+h)d(a+b')+k d^2(a^2+b'^2)
                      +a b'(g+d(a+b'))}{h}<1.44 .              \tag{85}
$$
For twice the hinge expectation in (84), the value at zero arguments is $k/\pi+h g$ and both first derivatives there are $(1+h)d$. For example use planar isotropic normal coordinates with projections at angle $\arccos h$. The overlap of the two positive semicircles has width $\pi-\arccos h$. Integrate the product of cosines or a single cosine there, with radial moments $2,\sqrt{\pi/2}$. Along an axis the second derivative is at most $2d^2k$ since the conditional negative part at the other coordinate only decreases. The mixed derivative at $x,y\ge0$ is twice the bivariate normal distribution function, at most $g+2d(x+y)$ by bounding both marginal densities. Integrating on the rectangle proves the upper formula.

The [rational test](../sim/cart/gate/test_cut_pressure.py) `test_two_ends` checks (85) over $64$ equal intervals in each of $p,z$, using $2\sqrt{pq}\le1$ and the positive upper coefficient of $A$ at its upper endpoint. Use $\arccos h\ge\sqrt{2(1-h)}(1+(1-h)/12)$ by integrating the first two terms of the binomial expansion of $(1-x^2)^{-1/2}$ about $x=1$ after factoring out $1/\sqrt{2(1-x)}$. With $3141/1000<\pi<355/113$ and the exponential series we have $K_1>0.246$, and (83) is less than $71b$ on every fraction interval.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the ratio cancellation, the two distance terms and the weighted integrand in `WallStep.tilt_ratio`, `WallStep.tilt_detect` and `WallStep.tilt_weight`. The comparisons, integration and numerical tests are outside Lean.

## Parabolic bounds in physical distance

**Paper.** For $\ell\ge30$ one can average the winning location by **distance from the midpoint**. The same table of one-sided Brownian probabilities then applies to every length. We use the notation and [height-band argument](#averaging-a-whole-band) of (68)–(69), but now $x$ denotes the signed physical displacement from the midpoint. The argument has not had independent AI review. No human has read this.

### Two slopes at the winning pin

Write $h(x)=\sqrt{1-4x^2/\ell^2}$, $r=\sqrt\ell\,h/2$, $A=\ell^{3/2}/4$ and $T=M-A$. At $T=t$ the physical ceiling and the winning noise are
$$
 C(x)=(A+t)r(x)-\ell^2 h(x)^2/8,\qquad
 z=t+A(1-h(x))=t+\frac{x^2}{\sqrt\ell(1+h(x))}.
$$
On $|x|\le\ell/4$ we have $C''(x)=1-(1+t/A)/(2h^3)$. For $-3.5\le t\le 2$ this is between zero and $0.544$. Condition on the bridge value $C(x)-e$ at $x$. The two arm lengths are $s_\pm=\ell/2\mp x$, with the positive direction going right. At distance $u$ on an arm, write $v=u/(1-u/s_\pm)$. The chord residual is $(1-u/s_\pm)B(v)$ for an ordinary Brownian motion $B$. Divide the conditional ceiling above the chord by $1-u/s_\pm$. Taylor's upper bound gives
$$
 e+m_\pm v+0.272 v^2,\qquad
 m_\pm=\pm C'(x)+C(x)/s_\pm
                 =\pm x/2+z/(\sqrt\ell\,h(x)).                  \tag{86}
$$
The two linear terms involving $x$ from the derivative of the radius and the change of chord cancel. Write $J(m)$ for the upper limit as $e\downarrow0$ of the survival probability under this parabola through time 4, divided by $e$.

For $|x|\le4.5$ both monitored times in the $v$ coordinate exceed 4. Indeed the shorter is $(\ell/4-|x|)(2-4|x|/\ell)\ge4.2$. By (1) the free winning mass per $dx\,dt$ is bounded above by
$$
                    \tfrac12\phi(z)J(m_+)J(m_-).                 \tag{87}
$$
Here the normal density of the ordinate has factor $1/r$, canceled by $r$ in (1). The two divided passage probabilities are relative to ordinary bridges pinned at the prescribed ordinate. No conversion between the time and displacement units is needed.

For the price calculation only the part $|z|\le1.15$ matters, as explained [in the recursion](cart-propagation.md#averaging-above-length-12). Take $x>4.5$ by symmetry. Then $z/(\sqrt\ell h)\le1/4$. Keep the inward factor $J(m_-)$ and replace $J(m_+)$ by
$$
                 x+2+0.8/\sqrt{\ell/4-x}.                       \tag{88}
$$
Indeed take the outward chord through time $v_0$, the smaller of 1 and the monitored time. Its slope is $m_++0.272v_0$. For a line of slope $b$ the survival derivative is $2\phi(b\sqrt{v_0})/\sqrt{v_0}+2b\Phi(b\sqrt{v_0})$ by reflection. Use $v_0\ge\min(1,\ell/4-x)$. Through $x=6.5$ we can therefore use $x+3$.

Beyond 6.5 write $w=x-6.5$. Since $m_-\le-3-w/2$,
$$
 J(m_-)\le e^{-3.8w}J(-3).
$$
Indeed translate Brownian motion by the positive drift $w/2$ under the slope $-3$ test and use the endpoint upper bound $B(4)\le e-12+16\cdot0.272$. Integrating (87) with (88) on **both** tails costs at most $1.70 J(-3)$ per unit height, since
$$
 0.399\big(8.5/3.8+1/3.8^2+0.8(2+1/3.8)\big)<1.70.
$$
For the singular term split off the last unit next to the search edge.

### A lower bound for the cap mass

The free $F_A(t)$ increases with $\ell$ and $t$ by the duration-four formula before (68). For fixed $\ell$ and $-3.5\le t\le1/2$ use on the whole search
$$
 C(x)-C(0)=x^2\left(\frac12-\frac{1+t/A}{2(1+h(x))}\right)
                      \ge0.228 x^2.
$$
On $[-4,4]$ interpolate this lower parabola at spacing $d=1/4$ with the vertical constant $C(0)=t\sqrt\ell/2$, subtracting $0.228d^2/4$ at every knot. From each outermost knot continue towards the bridge endpoint with outward slope $1.824$. This is below the parabola by the interpolation error and the tangent inequality. Impose the extra lines through both physical endpoints. At the first knot of height $H$ and gap $g\ge0$ the incoming transition weight is
$$
  \phi_s(H-g)\big(1-\exp[-2g(1.824+H/s)]\big),\qquad s=\ell/2-4 ,
$$
with $\phi_s$ the centered density of variance $s$. Continue the two symmetric products to the middle, integrate the square there and divide by $\phi_\ell(0)$. This lower bound uses only ordinary killed transitions.

### Numerical allowances for the two tables

**Computer-assisted.** [The checker](../sim/cart/gate/height_parabola.h) uses the [same binary64 convention](#numerical-allowances) as the location calculation. It has not had independent AI review. No human has read this.

For $J$ use slopes $i/64$ from $-3$ to $2.5$. Replace the upper parabola by chords of spacing $d=1/4$. In gaps $g,g'$ a rise $D$ gives the transition
$$
      \phi_d(g'-g-D)(1-e^{-8gg'}).
$$
At the first step use $8g'\phi_d(g'-D)$ by reflection and division by $e$. For the cap use the same transitions in the direction of integration. Truncate cap gaps at 30, a lower bound. For the upper integral truncate at 32. The discarded mass is below $10^{-12}$, since the roof without starting slack never exceeds 14.36. With the entrance factor on the first step, drop all remaining survival factors. At any of the 16 times $v$ a discarded gap requires $B(v)<-17.6$ in this limit. The conditional mean of the first gap's positive part is at most $|B(v)|+1.4$ by normal regression. Summing gives at most $128(2\phi(8.8)+1.4\bar\Phi(8.8))$.

Use [22 Gauss points](../sim/cart/two/README.md) per unit panel. On the ellipse of parameter 3.5 the imaginary part has modulus below 0.804 and the real part is between $-0.447$ and $32.447$. Every incident kernel with just this argument complex has modulus below 1000. For the transition use $|D|<1.16$ and
$$
 (2/\sqrt{2\pi})\exp(2\cdot0.804^2)(1+\exp(8\cdot0.447\cdot1.16))<1000 .
$$
For negative real part this follows by completing the square in the reflected term, and for nonnegative real part its extra factor has modulus at most one. For the first divided kernel use $8\cdot33$ times the unreflected bound. The outer cap slope including $H/s$ lies between 1 and 2.7. The [ellipse error](#error-bounds-for-the-marked-integral) is below $7\cdot10^{-24}$ times the bound per panel. Every ordinary real transition integrates to at most one in either argument. Each quadrature transition sums to at most $1+32\cdot7\cdot10^{-24}\cdot1000$. Replace coordinates successively from left to right. In the upper integral the preceding total weight is below 6600, even using $32\cdot8\cdot32\cdot0.8$ at the first step and the subsequent row bounds. In the cap integral it is below 33 by the endpoint density bound. The following real factors integrate to at most one beyond the next coordinate and we allow a factor 32 for that coordinate. Thus the errors for the two products are at most
$$
 32\cdot7\cdot10^{-24}\cdot1000^2\cdot32
    \begin{cases}
        16\cdot6600 &\text{for the upper integral},\\
        33\cdot33\cdot50 &\text{for the cap},
    \end{cases}
$$
below $10^{-9}$ in each case. Here 50 bounds the reciprocal return density.

For rounding, the gaps at quadrature nodes have absolute error below $10^{-14}$ and the roof rises below $10^{-12}$ by the displayed polynomial formulas. With gaps at most 32, the error in $2(g'-g-D)^2$ is below $2\cdot10^{-10}$ by direct propagation. For the Gaussian factor use the sharper derivative bound $|4u e^{-2u^2}|<2$ with error below $2\cdot10^{-12}$ in $u=g'-g-D$ and relative error below $4\cdot10^{-16}$ on the final square. The outer argument uses $s\ge11$ and $|H|<40$, giving the same $10^{-10}$ exponential allowance including the error of `falloff`. In $8gg'$ use $10^{-8}$ on the reflected exponential, also at the outer line. The smallest positive quadrature gap exceeds 0.0028. Relative allowances $10^{-10}$ on weights cover density constants, the first linear factor and positive dot products of at most 704 terms. Allow $10^{-9}$ relative on the last sum and products including the middle division. Add $10^{-8}$ or subtract $10^{-9}$ before rounding out to units of $10^{-8}$, respectively.

## One allowance for an entire selected frontier

**Paper.** Compare two laws on **the same observed signed splits**. One keeps all upper tests, the other forgets some tests from before the root. The expected sum of the errors over an arbitrary stopping frontier can be charged to a *single* change in the root midpoint mean. There is also a local rule for charging the new contact at a split. Both comparisons use the joint distribution of the two selected children. They have not had independent AI review. No human has read this.

Start on $[0,s]$ with upper tests $V$ and additional tests $U$ as in (1). Call the law with both sets $\mu$ and with just $V$ the reference. Expose a finite signed tree under $\mu$, stopping decisions being made from the signed pins already observed. A deterministic upper bound on the depth suffices. For each frontier interval $I$, let $\mu_I$ be its conditional law given those pins and $\nu_I$ the corresponding reference at the **same** pins. Thus $\nu_I$ keeps every new signed ceiling and every surviving test from $V$. It removes only $U$. These laws are on the bridges with their local chords subtracted. All pins here include location and height. For an interval $I$ put $d_I(y)=\operatorname{dist}(y,\partial I)$ inside and zero outside, writing $d=d_{[0,s]}$. In the notation of (74),
$$
                   B_\mu(d)=-2 E_\mu W(s/2).
$$
For the full optimal residual pruning costs $K_I$ and any $M>0$,
$$
 E_\mu\sum_{I\ \mathrm{frontier}}
     \left| E_{\mu_I}\min(K_I,M)-E_{\nu_I}\min(K_I,M)\right|
       \le \sqrt{\pi/8}\,\frac{12}{5\sqrt[6]6}\,M^{5/6} B_\mu(d).             \tag{89}
$$
The coefficient is less than $1.116$. The cap can vary with the exposed data if bounded by $M$. In particular the right side does not need a count of the leaves.

For a frontier consisting of the two children, and more generally for any such frontier,
$$
             E_\mu\sum_I [ B_{\mu_I}(d_I)-B_{\nu_I}(d_I)]
                                   \le B_\mu(d).                 \tag{90}
$$
Each difference is nonnegative. At a fresh reference, (90) for one split bounds the debit that was missing from the transfer (74) with $a=0$. It needs both conditional reference midpoint means, one on each side of the actual pin. These are not free child means.

### Disintegrating the allowance

Raise only the tests $U$ by $\delta d$, leaving $V$ in force. Let $T(\delta)$ be the new raw mass divided by the old mass. Raising *all* tests only increases this ratio. By Gaussian translation as in (79),
$$
          1\le T(\delta)\le E_\mu\exp(-\delta S_d-\delta^2 s/2),
          \qquad \limsup_{\delta\downarrow0}(T(\delta)-1)/\delta\le B_\mu(d).
$$
Use common positive pin gaps before taking contact limits. In a frontier interval let $T_I(\delta)$ be the corresponding ratio for raising only the surviving $U$ by $\delta d_I$, with the reference constraints fixed. Since $d_I\le d$, disintegration gives
$$
         E_\mu\sum_I(T_I(\delta)-1)
           \le E_\mu\left(\prod_I T_I(\delta)-1\right)\le T(\delta)-1.          \tag{91}
$$
Indeed apply (1) repeatedly in the two unnormalized integrals. Each split contributes the same geometric factor at the fixed pins. Each admissible history in the original integral remains admissible. The tests on each final arm in the raised integral are at least as loose as those defining $T_I$. Integrate over the original histories, discarding any additional nonnegative mass. This also works for a rule which exposes one branch at a time before deciding which interval to split next. At an original root contact $d$ vanishes linearly and the same entrance scale is used before and after raising. At a new pin the old tests have strict slack almost surely, so no new entrance scale is introduced by $U$. Earlier ties and fixed domain edges are null by (1). The first inequality just uses $T_I\ge1$.

For each such arm, Gaussian translation gives
$$
       \frac{E_{\mu_I} e^{-\delta S_{d_I}}}{E_{\nu_I} e^{-\delta S_{d_I}}}
                              \le T_I(\delta).
$$
The left side raises all constraints in both kernels. The extra tests pass more often if the raised reference constraints are tightened back to their original values, by association. Pass from common positive gaps as in (79). The derivative on the left is the difference in (90), nonnegative by midpoint order. Use (91) and Fatou. This proves (90). The proof also works for other continuous nonnegative profiles with the regularity in (74), with each arm profile dominated by the root profile and with nonnegative differences, for example for concave arm profiles.

### Pricing all the terminal costs

Let $l=|I|$, $b=l^3/12$. Write $\Delta_I(a)$ for distance in total variation of the laws restricted to the middle $[a,1-a]$ in relative time, $0<a\le1/4$. Then
$$
         \Delta_I(a)\le \sqrt{\pi/8}\sqrt{\frac{1-a}{la}}\,
                       \liminf_{\delta\downarrow0}\frac{T_I(\delta)-1}{\delta}.  \tag{92}
$$
Apply [the enlargement proof](#enlargement-under-the-restricted-bridge) of (21)–(24) to the whole middle interval. On its revealed coordinates the ratio of $\delta d_I$ to the free marginal standard deviation is at least $\lambda=\delta\sqrt{la/(1-a)}$. The reference stays fixed. Interpolate the shift linearly to the two outside pins. It is bounded by $\delta d_I$ and nonnegative. Subtracting it from the unrevealed pieces makes the reference tighter, so (23) still holds for the raised extra tests. Thus (21) gives the upper bound $(T_I(\delta)-1)/(1-e^{-\sqrt{8/\pi}\lambda})$. As there, use finite grids, then continuous tests and contact limits. Let $\delta$ decrease to zero to obtain (92).

Two paths agreeing on this middle interval give costs differing by at most $2b(4a)^3$, by [the end-strip comparison](#whole-subtrees-at-the-two-pins) at each end. At all times use the same deterministic tie convention. For $m=\min(M,b)$ it follows that the absolute difference of the two clipped expectations is at most
$$
             \int_0^m \Delta_I\left(\frac14(u/(2b))^{1/3}\right)\,du .
$$
For completeness, for any finite nested list of middle intervals there is one coupling with probability of disagreement on each equal to the corresponding total variation distance. Start on the largest interval, pairing the common part of its two marginal laws identically there. Lift the pairing to full paths by conditional laws. From the remaining measures do the same for the next smaller interval and continue. All previously paired mass agrees on the smaller projection, so removing it removes exactly that mass from the common part there. Pair the final remainders arbitrarily. Use this construction for a partition of the $u$ integral, with the left endpoints, bounding the first piece trivially. Integrate the probability of absolute difference exceeding $u$ and take the mesh to zero by monotonicity. This proof does not require choosing couplings measurably in a pin.

At the argument of $\Delta_I$ in the integral, $\sqrt{(1-a)/(la)}\le2/(6^{1/6}u^{1/6})$. Integrate, use (92), then (91) and Fatou to obtain (89). For the numerical coefficient use $\pi<355/113$ and raise to the sixth power.

### Bounded charges on many levels

A charge on a node of length at least $r$ which only uses its middle half and has conditional range of width at most $A$ costs at most $A\Delta_I(1/4)$ to compare. Even for **all nodes of length at least $r$** in the signed tree, the expected sum of the absolute differences between conditional means, keeping the realized history fixed, is bounded by
$$
          \frac{\sqrt{3\pi/8}}{1-\sqrt{3/4}}\,
                            \frac{A}{\sqrt r} B_\mu(d).           \tag{93}
$$
Indeed group by length in $[v,4v/3)$ for $v=r(4/3)^j$. Each group is contained in a stopping frontier, by stopping the first time below $4v/3$. Apply (91)–(92) and sum. The charge may depend on the history, for example it may include the two proposed child prices as functions of the winning pin. One must include their variation when bounding its range. The reference uses the full observed signed history since entering this root. These estimates alone do not bound the error of restarting the whole tree at a different random cut.

### What the two new contacts cost

**Paper.** In the one-split case of (90), use the free reference, observing a signed pin as in (86). For each arm let $s$ be its length, $u$ distance from the pin and $v=u/(1-u/s)$. To bound $B_\nu(d_I)$ above, it suffices to put a **lower** wall under the exact conditional ceiling. This makes the conditional midpoint lower by association, using common positive gaps at the contact. In transformed Brownian motion coordinates it suffices that
$$
               m v + c\,v^2/(1+v/s)                              \tag{94}
$$
is below the true ceiling on its domain. Use $m$ at or below the corresponding slope in (86). For $0<h\le s$, $d_*>0$ with
$$
                 d_*-m\le4ch/(1+h/s)^2,
$$
use the line $mv$ through time $h$, continued from there with slope $d_*$. Indeed $(v-h)(1+v/s)/v^2\le (1+h/s)^2/(4h)$ by completing the square in $1/v$. Assume $c\ge0$. Extend this lower test over all positive times, even beyond the true test. The continued line has positive slack at the remote end on returning to bridge coordinates.

In this lower law bound pressure for $d_I$ by the derivative of log mass on raising the wall by $\delta u$. This change is larger than $\delta d_I$ and corresponds to raising **both** slopes by $\delta$ in the motion coordinates. Write $R(y)=\bar\Phi(y)/\phi(y)$ and
$$
                 a=-m\sqrt h,\qquad b=(2d_*-m)\sqrt h.
$$
Then the upper bound is
$$
             \sqrt h\,\frac{R(a)+R(b)-(b+a)(1-bR(b))}
                                {bR(b)-aR(a)} .                  \tag{95}
$$
Indeed at inward starting gap $e$ use the moving chord, giving the added constant $e$ in Brownian motion coordinates. For gap $g>0$ at $h$, pinned reflection gives a survival factor $1-\exp(-2eg/h)$. On the rest the survival probability from this gap is $1-\exp(-2d_* g)$. Divide the integrated mass by $2e$ and take the limit. Apart from the common return density this gives
$$
       \int_0^\infty (g/h)\phi_h(mh-g)(1-e^{-2d_*g})\,dg
              =\phi(a)(bR(b)-aR(a))/\sqrt h ,
$$
with $\phi_h$ the centered Gaussian density of variance $h$. Complete the square in the second term. Differentiate the expression for the simultaneous slope increase using $R'(y)=yR(y)-1$, $a'=-\sqrt h$, $b'=\sqrt h$. This proves (95). For the comparison with the tent, the derivative of the log mass for the tent is exactly its pressure by Gaussian translation, since it vanishes at both endpoints.

**Computer-assisted.** For $\ell\ge64$, displacement $|x|\le2$ and $-2\le z\le2$, the sum over both reference arms obeys
$$
            B_{\nu_L}(d_L)+B_{\nu_R}(d_R)<
                  \begin{cases}4.94&z\ge0,\\6.08&z<0.\end{cases}            \tag{96}
$$
These are conditional bounds with no distributional hypothesis on how often these pins occur. They have not had independent AI review. No human has read this.

To verify (94) before dividing by $1-u/s$, write $y$ for a second physical position measured from the midpoint, and $h_x=\sqrt{1-4x^2/\ell^2}$, likewise $h_y$. Subtract the tangent from $C$ at $x$. The remainder divided by $(x-y)^2$ is
$$
              \tfrac12-\frac{1+t/A}{2h_x(1-4xy/\ell^2+h_x h_y)}.
$$
This follows by rationalizing the circle term, or by squaring $1-4xy/\ell^2$ and subtracting $h_x^2 h_y^2$. Since $t\le z$, $A\ge128$, $h_x>0.998$, $h_y>0.866$ and $4xy/\ell^2\le1/32$, take $c=0.222$. Both arm lengths are at least 30. For $|x|/2$ in $[i/32,(i+1)/32]$ put $w=-0.251$ for negative noise and zero otherwise. Take slopes $w-(i+1)/32,w+i/32$ in (94). Use $k=38$ for negative noise and 35 otherwise. Take $\sqrt h$ on the two sides to be $(k+1+\lfloor3i/8\rfloor)/32$ and $(k-\lfloor i/3\rfloor)/32$, with $d_*=m+4ch/(1+h/30)^2$.

The [rational check](../sim/cart/gate/test_cut_pressure.py) `test_frontier_contact` verifies positivity and the bound in all 32 cells for each sign. It expands $R$ by $R'=yR-1$ through 64 even and odd terms each. The initial value $\sqrt{\pi/2}$ uses Machin bounds to within $10^{-17}$ with multiplier at most $3^8$ from the even series. For $|y|<4$ each series tail is at most twice the magnitude of its first omitted term by geometric comparison. The check also verifies the coefficient in (89).

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the product and integral inequalities in `WallStep.frontier_product` and `WallStep.frontier_integral` given the relative masses and the disintegration bound. It checks the two-line comparison in `WallStep.motion_bend`. The Gaussian laws, entrance limits and numerical verification remain outside Lean.

## Averaging the change at both midpoints

**Computer-assisted.** In (90) one can bound the **net increase** over all winning pins and all earlier upper tests, without excluding distant cuts or extreme heights. At any starting length $l\ge6$, write $Q=\min(Z_*^2,l^3/96)$ for the signed payment, $B=B_U(d)$ for the incoming midpoint pressure, and $B_1,B_2$ for the conditional midpoint pressures in the two selected children. Then
$$
            E_U[B_1+B_2]-B\le A_0+\frac{16}{l}E_U Q .           \tag{97}
$$
Here are valid $A_0$ for every length at or above the given threshold. The proof and numerical checks have not had independent AI review. No human has read this.

| Minimum length | 6 | 96 | 128 | 192 | 256 | 384 | 512 | 768 | 1024 | 2048 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $A_0$ | 9.16 | 8.85 | 8.44 | 8.08 | 7.92 | 7.76 | 7.68 | 7.60 | 7.56 | 7.50 |
| Near radius | all | 20 | 20 | 21 | 21 | 22 | 22 | 23 | 23 | 24 |

In particular **a price of 0.0635 times the midpoint pressure can be carried from length 384 onwards**. For $0\le c\le0.0635$, if both conditional child prices are for $E K+cB$ with their own incoming pressures, the analogous parent price is at least their sum averaged under the actual signed pin law **plus 0.0003**. Indeed the signed recursion leaves $Q$, and (97) leaves at least
$$
       (1-16c/384)\,0.494384 -7.76c>0.0003.
$$
Use the [payment from 384](cart-propagation.md#the-extension-from-384). Its midpoint test applies directly to $Q$, since on each paid layer the signed winner has at least the specified noise magnitude. Thus for a free root above 384 we may price $E K+cB$ on its first frontier at or below 384, with no pressure term remaining at the root. In particular a uniform lower bound $E K+cB\ge \alpha l$ for $96<l\le384$ would give rate at least $\alpha$ above 384. This has not been verified at $\alpha=3/L$.

### The two child midpoints as one process

Use physical coordinates on $[0,l]$, $y=l/2$, $x\in J$, $D=|x-y|$, $v=2D/l$, $h=\sqrt{1-v^2}$ and $k=1-v/(1+h)$. Put
$$
 F_x=2W(x)-2W(x/2)-2W((l+x)/2),\qquad
 V_x=W(x)-(1-v)W(y).
$$
At the random signed winner $X$, $E_U F_X=E_U(B_1+B_2)$ by the child chord formula. At a **fixed** $x$, $E_U F_x\le B$ since the two child tents sum to at most the parent tent, by positivity of pressure. Also $E_U V_x\le0$ by convexity of the mean. Write $G_x=F_x-E_U F_x$, $H_x=V_x-E_U V_x$ with the means taken at fixed $x$.

At the winner, $Z_*-N\ge l^{3/2}(1-h)/4$ in the midpoint notation, so
$$
           H_X\ge V_X\ge k^2 D^2/4+kD Z_*/\sqrt l .              \tag{98}
$$
Use $h-(1-v)=vk$ and $(1-v)/(2(1+h))=k^2/4$. Completing the square gives
$$
        \frac{15}{64}k^2D^2\le H_X+16Q/l+(-H_X-0.15l^2)_+ .
$$
On saturation just use $D\le l/4$, $k\le1$ and $16Q/l=l^2/6$. Thus the left side of (97) minus $16E_U Q/l$ is bounded above by
$$
        E_U\sup_{x\in J}\{G_x+H_x-15k^2D^2/64\}
               + E_U\sup_{x\in J}(-H_x-0.15l^2)_+ .             \tag{99}
$$

### Removing all earlier restrictions

**Paper.** The centered ordinates under the tests are dominated by the free Gaussian ordinates in convex order. We only need finite maxima of affine functions, then continuity. Here is a proof of this form of the Gaussian convex comparison. Work on a finite grid in standard Gaussian coordinates, with an upper restriction of positive probability. Realize this Gaussian as $Z_1$ of a vector Brownian motion. Under the restriction, $M_t=E[Z_1\mid Z_s, s\le t]$ is a martingale. For $t<1$ its derivative in the current position $Z_t$ is the conditional covariance of $Z_1$ divided by $1-t$, by differentiation of the translated normal density. This matrix lies between zero and the identity in quadratic form, by the [log concavity proof of (10)](cart-barrier.md#from-the-grid-to-continuous-cart) with free variance $1-t$.

For clarity, on compact time intervals before 1 the conditioning density process is the positive heat smoothing of the indicator divided by its initial value. The coordinate process still has identity quadratic variation, with a drift given by the gradient of the log smoothing by the Brownian change of measure. Thus $M_t$ has quadratic variation rate the square of the displayed derivative matrix, at most the identity. For a Lipschitz convex function $f$, smooth it by Gaussian variance $1-t$ and evaluate at $M_t-M_0$. Itô's formula and the backward heat equation give nonpositive drift, since the smoothed Hessian is positive semidefinite. The martingale integrand is bounded by the Lipschitz constant. At time zero the result is the free expectation of $f$. Take $t\uparrow1$ using square integrability to obtain the comparison. Pass to continuous tests and contacts as in (75), then take dense maxima by continuity and the centered moment bounds. This proves the claim without a uniform lower bound on the mass of the tests. No human has read this and it has not had independent AI review.

Apply this comparison to each maximum in (99). In the second term the free $V_x$ consists of the residuals on two half bridges. By reflection the expectation is at most
$$
        2\int_{0.15l^2}^\infty e^{-4w^2/l}\,dw
             \le \frac{5}{3l}\exp(-0.09l^3)<10^{-5}\quad(l\ge6).
$$
In the first term, the free $F_x+V_x$ has increment variance at most $13|x-x'|$. To see this one may use a Brownian motion in both formulas, subtracting the root chord where necessary. The chord adds the same $W(l)$ to the motion formula for every $F_x$, hence cancels in its increments. On the right half $V_x$ also subtracts $v W(l)$ in motion coordinates. For $x'<x$ the three motion increments in $F_x-F_{x'}$ have lengths $x-x'$ and twice $(x-x')/2$. The two half-size increments are disjoint and either overlap with the first only decreases the variance, giving at most $8(x-x')$. The increment variance for $V$ is at most $x-x'$ by orthogonal projection off the midpoint and endpoint. The cross covariance is at most $2(x-x')$. Indeed the unprojected main motion increment has this bound with the $F$ increment. The projection on the endpoint contributes zero, and the subtracted midpoint term contributes a nonpositive change since $\operatorname{Cov}(F_x,W(y))=-l/2-D$ for the uncorrected motion formula and $1-v$ decreases with $D$.

By Gaussian comparison for maxima we can therefore replace $G_x+H_x$ in the first supremum by $\sqrt{13}\,B(x-y)$ for a two-sided Brownian motion $B$, retaining the same deterministic offsets. On a finite set interpolate the independent Gaussian vectors with coefficients $\sqrt{1-t},\sqrt t$ and use the smooth maximum $\log\sum_i e^{b x_i}/b$ including offsets. Gaussian integration by parts gives derivative $b/4$ times the expected sum of pairwise increment variance increases weighted by products of the two exponential shares. Take $b\to\infty$ and use dense sets.

### A numerical bound on a parabolic maximum

**Computer-assisted.** We use
$$
                 E\sup_{w\in\mathbb R}(B(w)-w^2)<0.829 .         \tag{100}
$$
For level $z>0$ on one half-line use the two tangents to $z+w^2$ at $w=3\sqrt z/8$ and $w=\sqrt z$. They meet at $11\sqrt z/16$. Write $u=\sqrt{11}\,z^{3/4}/2$. The standardized height at the junction is $u$, the first intercept divided by the square root of the junction time is $5u/8$ and the last slope multiplied by that square root is $u$. By reflection before the junction and line survival afterwards, the probability of staying below the two pieces is
$$
                1-\phi(u)\{2R(u)+R(u/4)-R(9u/4)\},
$$
where $R=\bar\Phi/\phi$ as in (95). Indeed condition on the junction value $y$ in standard units and integrate the product of $1-\exp(-5u(u-y)/4)$ and $1-\exp(-2u(u-y))$ through $y=u$. Square for the two independent sides. This is a lower bound on the distribution function of the maximum.

The check `test_average_midpoint_increase` in [test_cut_pressure.py](../sim/cart/gate/test_cut_pressure.py) integrates the resulting upper tail through 4 by left sums at spacing $1/4096$, using monotonicity of the true tail. Use the [integer exponential and Mills bounds](cart-barrier.md#integer-checks-for-the-midpoint-test), rounding $u$ down on the $1/1024$ grid for the density and both positive Mills terms and rounding the negative term's argument up from the *upper* grid endpoint. The sum including the grid width is $33945421705/(4096\cdot10^7)$. Above 4 the single tangent at $\sqrt{z/3}$ gives tail at most $2\exp(-8 z^{3/2}/(3\sqrt3))\le2e^{-3z}$, with integral below $10^{-5}$. No human has read this and it has not had independent AI review.

For a near radius $t$ in the table take $c$ to be $15k^2/64$ at $v=2t/l$ using the minimum length, or $v=1/2$ for the all-location row. On the near part the drift in (99) is at most $-cD^2$. Extend this parabola to the line and apply (100) by scaling for an upper bound $0.829(169/c)^{1/3}$. On the remaining part $15k^2/64\ge1/8$. Add the positive part of the far supremum with drift $-tD/8$. Its expectation is at most
$$
                         (208/t)\exp(-t^3/1664).
$$
Indeed on each side the exponential of the drifted motion times $t/104$ is a nonnegative supermartingale with mean $\exp(-t^3/1664)$ at time $t$. Use the maximal inequality after $t$ and integrate the tail. The checker verifies the totals with the square root for $h$ rounded down at six decimals, and upper bounds negative exponentials by reciprocals of positive Taylor sums through degree 63. This proves (97).

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the identities and capped reserve of (98) in `WallStep.winning_radius` and `WallStep.midpoint_reserve`. It checks the price step from 384 in `WallStep.midpoint_step`, given the growth bound and payment floor. The probability and numerical inputs remain outside Lean.

## Charging both child laws to the same cap

**Paper.** At any fixed winning location and height the two conditional child laws cannot move far from the reference laws while keeping the full allowance in (12). The loss in that allowance is at least a **product of two factors**, one for each arm. The bound uses no height derivative or comparison at another height. It applies even when the tighter history adds outer contacts. It has not had independent AI review. No human has read this.

### A comparison at the winning height

Use the [signed pin setting](#the-measure-at-the-winning-cut) with $U\le V$, and a strict pin $(x,m)$ with $f_U>0$. Take
$$
             H=F_U(m)/F_V(m),\qquad g=f_U(x,m)/f_V(x,m)
$$
in consistent normalizations. Use $\nu_j,\mu_j$ for the laws on arm $j$ at the pin under $V,U$, respectively. Run each arm from its remote endpoint at time 0 to $x$ at time 1. Write $\xi_j$ for the same arm under $V$ with **only the cap** $M\le m$ in place of the pin. This last law integrates over the ordinate at $x$. In comparisons of ordinates use the original noise, or subtract the **same fixed chord** through $C_m(x)$ in all three laws.

Choose any $0<a_j<1$. Use total variation in the convention $\sup_E|P(E)-Q(E)|$ and set
$$
 B_j=\|\xi_j-\nu_j\|_{\mathrm{TV},\{a_j\}},\qquad
 \Delta_j=\|\mu_j-\nu_j\|_{\mathrm{TV},[a_j,1]} .
$$
Then
$$
            g(1+B_L\Delta_L)(1+B_R\Delta_R)\le H.                \tag{101}
$$
Only **one ordinate** per arm is needed in the reference coefficient. For example one can use any lower bound from a single threshold. The distances charged cover the entire two final path segments.

First take common positive inward displacements at the two outer endpoints. On arm $j$ let $E_j$ mean passing the extra upper tests. Then $g=\prod_j\nu_j(E_j)$ by (1). Also $H\ge\prod_j\xi_j(E_j)$ by association under the cap with $V$. This is where both arms enter. They need not be independent under the cap.

On one arm omit the subscript. Up to each time $t<1$ the likelihood $L_t$ of $\xi$ relative to $\nu$ is a **decreasing function of the ordinate at $t$**. Indeed conditional on that ordinate the earlier laws coincide. In the remaining kernel the cap law integrates continuations to lower ordinates at $x$ with nonnegative weights, whereas the pin law uses the entrance at the highest allowed ordinate. The ratio for any lower endpoint against a higher one decreases in the starting ordinate. On a finite grid this follows from the endpoint tilt and association at the higher endpoint, or by swapping tails of two paths at their first meeting in the continuous kernel determinant. Take the pin entrance limit. Thus $L_t$ is a likelihood martingale under $\nu$, with $E_\nu(L_t-1)_+\ge B$ for $t\ge a$ by Jensen. The support on any prefix ending before 1 is common, by bridge support and the positive entrance density.

For a box $D$ of upper tests between $a$ and $c<1$, with $p=\nu(D)$, we claim
$$
                     \xi(D)-p\ge Bp(1-p).                         \tag{102}
$$
Use finitely many tests first. If one of them requires $L_t\ge 1-Bp$ on passing, the conditional mean of $L_t$ on passing that test is at least $1-Bp+B$. Indeed the negative part of $L_t-1$ is at most $Bp$ there and the mean positive part cannot decrease. The ratio for all tests is at least as large by association of $L_c$ with the other passing events under $\nu$ given this test. Otherwise at every first violation $L_t\le1-Bp$ by monotonicity, so $\xi(D^c)\le(1-Bp)(1-p)$. Both cases give (102), including null boxes by the inequality itself.

Include earlier tests through $a$ by weighting by their conditional probability given the ordinate at $a$. It is the same decreasing function for both laws. Superlevels of the resulting weight on $[a,c]$, including the indicator of the later tests, are upper boxes. For each superlevel $D$ and any event $A$ observed from $a$ onwards,
$$
            \nu(A\cap D)-\nu(A)\nu(D)\le p(1-p).
$$
Integrate (102) over levels and divide by the $\nu$ probability of passing. This proves $\xi(E)/\nu(E)\ge1+B\Delta$ for tests ending by $c$. Take dense tests and let $c\uparrow1$, using bounded convergence, continuity and strict slack at the winning pin. The limiting event at 1 is included by continuity for a closed test reaching 1. Multiplying yields (101). Finally take the outer entrance limits. Normalizations in $H/g$ cancel even for different contact types. The conditional laws converge weakly on the stated segments by the collars in (1). Total variation is lower semicontinuous there by testing against bounded continuous functions. This proves the result.

### A charge for a specific missing tail

One may replace either factor in (101) by the following one. At a fixed interior time use the event of exceeding a fixed threshold. Let its probabilities under $\nu,\xi,\mu$ be $p,q,u$ with $0<p<1$. The replacement is
$$
          (1-u)\frac{1-q}{1-p}+u\frac qp
            =1+\frac{(p-q)(p-u)}{p(1-p)}.                        \tag{103}
$$
Indeed the conditional passing probability given this ordinate under $\xi$ dominates that under $\nu$. The past is common and the future has the lower endpoint mixture. Under $\nu$ that passing probability decreases in the ordinate by the same endpoint order on both sides. Thus the one-ordinate likelihood $L$ has mean under $\mu$ at most $\xi(E)/\nu(E)$. Its mean on either piece under $\mu$ is at least its mean on that piece under $\nu$ by the decreasing tilt. This proves (103). One can use any finite partition into intervals and sum the corresponding terms instead. Pass to contacts as above, using absence of atoms at the thresholds. Both $q$ and $u$ are at most $p$.

### Four prices instead of a continuum of errors

Suppose the pin cost has a conditional floor
$$
             d+\sum_{j=L,R}(h_j-b_j\Delta_j)_+,
              \qquad 0\le h_j\le b_j,\quad b_j>0.
$$
For example use a local payment plus uniform child prices in $d$. If a score dominated by a child's residual uses only $[a_j,1]$ and has range of width $b_j$, take $h_j$ to be the positive excess of its reference mean over that child's uniform price. For a trial $w$, the adverse contribution per unit loose density is at most $H$ times
$$
        \max_{s_j\in\{0,h_j/b_j\}}
          \frac{(w-d-\sum_j(h_j-b_js_j))_+}
               {(1+B_Ls_L)(1+B_Rs_R)} .                         \tag{104}
$$
Truncate $\Delta_j$ at $h_j/b_j$ in (101), which only weakens the constraint. For any proposed nonnegative upper bound, multiply by the denominator. The inequality for the numerator before taking the positive part is affine in each variable separately. Interpolate twice. This also works for interval lower bounds on $B_j$ and a uniform upper bound on the adverse expression throughout a band, since the preceding cumulative ratio dominates $H$. It does not require that an optimizing pair of errors can actually occur.

For instance take $w-d=1$, both $b_j=1$, both $h_j=1/2$ and both $B_j=1/4$. The factor multiplying $H$ falls from 1 to $64/81$. These are illustrative parameters. A lower bound on the full CART risk still requires actual reference probabilities and prices. A score using the remote endpoint segment before $a_j$ requires a further estimate.

The [finite test](../sim/cart/gate/test_cut_pressure.py) checks (101) and (103) with rational weights for all 6561 pairs of upper boxes on two four-site Markov arms sharing a three-valued ordinate.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the two alternatives in (102), the tail algebra, affine interpolation and the final sign in `WallStep.cap_detect`, `WallStep.cap_tail`, `WallStep.cap_edge` and `WallStep.cap_arms`. The likelihood and probability comparisons are on paper.

## A lower envelope for every older test

**Paper.** A second comparison in [the location average](#one-bound-across-all-winning-locations) forces **positive mass on profitable pins**. For fixed curvature, one slope and one distance at each end suffice to bound all the older ceilings from below at every descendant. This addresses the [renewed cap obstruction](#why-pointwise-prices-alone-cannot-reach-three). Lowering the law by a fresh, arbitrary cap at each step may violate the lower envelope. The argument has not had independent AI review. No human has read this.

### A band that pays for favorable locations

Write $V_-\le U\le V_+$ for incoming ceilings in the pin setting of (1), ordered by extending absent tests by $+\infty$ and taking minima. For $a<M\le b$ and a partition into location regions $B_i$ let
$$
   q_i(V)= P_V(B_i;a,b)/F_V(a).
$$
Each numerator and denominator uses its own law's normalization. In particular one can use a contact law at one comparison and no contacts at the other. By (12) twice,
$$
       \alpha_i:=q_i(V_-)\le q_i(U)\le q_i(V_+)=:\beta_i .       \tag{105}
$$
Use positive cap masses. If a lower reference is infeasible, use $\alpha_i=0$. One may take the best bound separately in each region, even using different comparisons. For lower ratios use a lower band mass and an upper preceding mass. Reverse these directions for upper ratios.

Suppose the price conditional on $M\le a$ is at least $v$, and the conditional floor on each pin in region $i$ in the band is $e_i$. These floors can use the [image comparison](cart-signed.md#8-integrating-a-crossing-without-a-location-for-the-negative-peak) and both child prices under the restrictions at that pin. The price conditional on $M\le b$ is at least $w$ whenever
$$
   0\le v-w+\sum_i\min\{\alpha_i(e_i-w),\,\beta_i(e_i-w)\}.        \tag{106}
$$
Indeed multiply through by $F_U(a)$ and apply (105) according to the sign of $e_i-w$. The right side is continuous and strictly decreasing in $w$. Its zero is the best bound from these intervals separately, by choosing each adverse endpoint there. When the comparisons coincide the update is the exact weighted average of the supplied floors. With $\alpha_i=0$ it recovers (13). For example, if the old optimum is $w_0$, just one region with $\alpha_i>0$ and $e_i>w_0$ strictly improves it. This remains valid with $b=\infty$, so the last band can earn positive credit too.

### Two inward derivative bounds

Use physical Brownian coordinates with the current noise chord subtracted. A surviving ceiling from an older cut outside the interval enters from the endpoint on that cut's side. Indeed its domain extends from the cut inwards and stops at one edge of the ancestor's search. In the current interval it is empty or begins at this endpoint, possibly covering the whole interval. Group by the side of entry even in that case.

Fix real $\kappa$. In each group store an upper bound $R$ on how far the tests extend inwards, and a lower bound $d$ such that each active ceiling $C$ satisfies
$$
             C'(t)\ge d+\kappa t
$$
in the inward coordinate $t$ wherever active. Store no test in an empty group. Since $C(0)\ge0$ at an observed pin, every active ceiling is bounded below by $dt+\kappa t^2/2$. Imposing this parabola throughout $[0,R]$ is a valid tighter test, including where the group has ceased to constrain the path. Take the minimum from the two sides. Several choices of $\kappa$ can be kept, taking the **maximum** of their lower bounds within each side. If the resulting test is infeasible at the far endpoint, one can still run (106) with zero lower ratios. For the upper comparison retain, for instance, the [quarter lines](cart-propagation.md#2-two-endpoint-lines), or upper bounds on the incident ceilings over subsets of their actual domains.

Consider a child of length $s=p l$ with its sibling of length $r=l-s$. The signed pin lies $s$ from the child's remote end, at ordinate $w=z\sqrt{sr/l}$ relative to the parent chord. Use subscripts 1 and 2 for the parent groups at the child's remote end and the other parent endpoint respectively. The remote group updates to
$$
               R'=\min(s,R_1),\qquad d'=d_1-w/s.                  \tag{107}
$$
At the new cut the old group from the other side has remaining reach at most $(R_2-r)_+$ and derivative at least
$$
                   d_2+\kappa r+w/s+\kappa t.
$$
Drop this group if $R_2<r$. Otherwise **restart the integration of the derivative at the new endpoint**, using the nonnegative slack of every surviving old test at the observed cut. An extrapolated lower parabola could have negative slack there. The derivative calculation is unaffected, since the old inward distance is $r+t$ and the subtracted child chord is $w(1-t/s)$.

The fresh ceiling is active up to $R_*=s-l/4$. For $y=(s-t)/l$ and $h_y=2\sqrt{y(1-y)}$ its child-coordinate value and reduced derivative are
$$
 \begin{aligned}
 C_*(t)&=m\sqrt l\,h_y/2-l^2h_y^2/8-w(1-t/s),\\
 C_*'(t)-\kappa t
    &= (1-2y)\left(l/2-\frac{m}{\sqrt l\,h_y}\right)+w/s-\kappa t .
 \end{aligned}                                                     \tag{108}
$$
Take $d_*$ to be the minimum of the second line on $1/4\le y\le p$. It suffices to test the two endpoints and any roots there of
$2A(1-\kappa)h_y^3=m$ by differentiation, with $A=l^{3/2}/4$. If the reduced derivative is constant either endpoint suffices. Taking the maximum instead gives a valid upper parabola for this contact at this curvature. At the new end store
$$
       R'=\max\{R_*,(R_2-r)_+\},\qquad
       d'=\min\{d_*,d_2+\kappa r+w/s\} .                           \tag{109}
$$
Omit terms for absent groups. Start empty at a free root. The restrictions still condition **the entire original bridge**. Equations (107)–(109) pass information about those restrictions to each child, with no change of law and no accumulated deletion error.

### When a lower parabola misses the far endpoint

The lower comparison in (105) still works if the **pinned ordinates of the comparison bridge are lowered**. Keep the entire search in the original coordinates. In particular use the original cap and the original chord in measuring the signed maximum on the comparison path. Subtracting the new chord without changing the cap would invalidate the argument.

Indeed on a finite grid, start with the looser law. Lowering the left endpoint by $e$ and the right by $f$, both nonnegative, multiplies its unnormalized density up to a constant by
$$
             \exp(-eW_1/\Delta_1-fW_n/\Delta_{n+1})
$$
where the ordinates are the first and last interior ones and the durations are those of the exterior gaps. This is a decreasing weight, as is the extra indicator for the tighter ceilings. The proof of (12) uses only this monotonicity. Under the looser cap at height $m$ the mean weight decreases as $m$ increases, and fixing the winning site at its highest allowed ordinate can only lower the mean further. Truncate the weight first and use monotone convergence. Take dense grids and then contact limits in the two separately normalized ratios as for (12). One can move the comparison endpoints strictly below all the tests first, using matching small inward displacements at the original contacts. The law on the interior search has a density relative to the ordinary bridge there, including after these shifts.

Consequently at either end one can choose the comparison ordinate strictly below both zero and all imposed parabolas reaching that end. This gives a positive lower-reference cap mass at any finite height. It does not guarantee a useful size. When the actual list of extents is known, there is another refinement. For tests covering the entire node with second derivative at most $K$, take the maximum of their derivative floor and $-Kt(l-t)/2$ before combining with the other tests. This follows by subtracting $Kt^2/2$ and using the endpoint slacks and concavity. A nonnegative ancestor height permits $K=1$ by (108). This refinement requires distinguishing partial tests from those known to cover both ends.

For a sufficient proof, use the [short terminal price](cart-signed.md#7-a-short-terminal-price-from-the-absolute-maximum) at $l<1.5$. Find prices in these states which at each larger length are covered by (106) through the last band. Use the same observed pin for both updates and for the current payment. Conditional expectation and finite induction down to the terminal rule then give the root price for the true residual. It remains to establish a uniform root price above $3l/L-1$ by a margin proportional to $l$ for all sufficiently large $l$. The [diagnostic](../sim/cart/gate/README.md#two-sided-averaging) tests the sensitivity to the envelopes. It does not verify these inequalities.

**Lean, conditional.** [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) proves (106) in WallStep.two_sided_band given the relative mass inequalities. WallStep.parabola_floor proves the lower bound obtained by restarting at slack zero given the derivative inequality. The Brownian comparison, the derivative inputs and the integrated prices are outside Lean.

## Evaluating the two comparison laws

**Paper.** At a fixed incoming state the [two-sided test](#a-band-that-pays-for-favorable-locations) can use a common free bridge on the middle half, with explicit endpoint weights even for the lowered comparison pins. This leaves only internal monitoring and the signed winner. No human has read this. It awaits independent AI review.

### The two exterior quarters

Use duration-four coordinates $Y(u)=2W(lu/4)/\sqrt l$ after removal of the original chord. At either end the tighter test from (107)–(109) is
$$
       Y(u)\le D u+K u^2,\qquad D=d\sqrt l/2,\qquad K=\kappa A/4.
$$
Take $\kappa\ge0$. On this first quarter let $D'$ denote the opposite coefficient if that test reaches the quarter, and $+\infty$ otherwise. For the upper bound on reach, round the distance up. Set
$$
    e=(-4D'-16K)_+,\qquad a=\min(D,3D'+8K),\qquad b=a+K .
$$
Use $D=+\infty$ if there is no test from this end. When both tests are absent the weight is 1. The quadratic
$$
                   -e+(a+e)u+K u^2
$$
is below both parabolas on $[0,1]$, since the differences are affine and ordered at both endpoints. Lower the comparison pin to $-e$ and use the larger of the two tangents at 0 and 1. This polygon joins $-e,(a-e)/2,b$ at $0,1/2,1$. It is still below the incoming test throughout the quarter. At the boundary with the search impose both adjacent constraints. For a looser bound from a single incident upper parabola $D u+K u^2$ active through the whole quarter, use the chords instead, taking $e=0$, $a=D+K/2$, $b=D+K$. Omit any other restrictions on this quarter in the loose comparison.

For either polygon let $y=Y(1)$ in the inward orientation, $c=a-y$, $r=b-y$, $M(t)=\phi(t)+t\Phi(t)$. The weight relative to the free bridge's search law, up to a constant independent of $y$, is zero for $r\le0$ and otherwise
$$
         e^{-ey}\big[M(c)-e^{2r(r-c)}M(c-2r)\big].                \tag{110}
$$
Indeed the changed transition density gives $e^{-ey-e^2/2}$. Conditional on the two outer-quarter ordinates the midpoint gap is $(c-Z)/2$ with $Z$ standard normal. The first linear piece, divided by inward contact slack, weights by the positive part of this gap up to constant factors. On the second piece multiply by $1-\exp(-2r(c-Z))$ on $Z<c$ by reflection. Complete the square to get (110). Use positive gaps first and pass to the entrance law. In the tighter comparison one may lower the endpoints of the original law by the same small slacks at its contacts. A line through the whole quarter is recovered at $a=b,e=0$.

If the loose test instead reaches only $0<q<1$ within this quarter, use its chord of slope $h$ through $q$ and then release. The weight is
$$
                  \sigma M((h-y)/\sigma),\qquad
                  \sigma=\sqrt{1/q-1}.
$$
Indeed $Y(q)/q$ has conditional law $N(y,\sigma^2)$, and the contact weight on the first piece is proportional to $(h-Y(q)/q)_+$. The weights at the two ends multiply, by the bridge decomposition given the two search endpoints. Their constants cancel separately for each pair of ratios in (105).

### What the residual calculation estimates

Use any bounded trial value $V$ on a bounded range of lengths and incoming states including the leaves, setting $V$ equal to the [short price](cart-signed.md#7-a-short-terminal-price-from-the-absolute-maximum) there. Let $B(s)$ be a lower bound from (106) for the conditional mean of the local signed payment plus the two **trial** values on the children, at state $s$. Use the full signed history to select the states. With $s_0$ the starting state,
$$
       E K_R \ \ge\ V(s_0)+ E\sum_{s\ {\rm internal}}(B(s)-V(s)).      \tag{111}
$$
Indeed the terminal mean is sufficient by conditioning on the signed history. Add and subtract the trial values along the tree. The sum of the actual local payments plus child trials less parent trials telescopes, and all comparisons are in conditional expectation at the reached nodes. Each comparison concerns one step only, so it does not require an induction hypothesis that the trial prices themselves are valid. In particular a negative residual is a debit. The distribution of states in (111) is still the original one. Replacing it by the loose law at every node has no justification from (105).

The [mesh calculation](../sim/cart/gate/README.md#residuals-on-reached-states) targets this expression. The deterministic work still required consists of enclosing the one-step means and controlling the signed sum of residuals on every sufficiently long root. Neither requirement is discharged by the numerical experiment.
