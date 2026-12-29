# How much of a signed CART history do we need?

*Paper argument, research proposals and mesh diagnostics. The uniform expectation bound is open.*

The target is [middle-half CART with perfect pruning from one long root](cart-long.md). The [current computer-assisted draft](cart-propagation.md#8-one-long-root) gives a normalized lower bound of 1.09418 against the equal-bin benchmark 3. A different sufficient test is to clear **3.001 in every terminal contact state** with an eight-cut score. That would give [more than 3.0005 above length 96](cart-gate.md), subject to the reductions in those notes.

The [ordered-wall comparison](#winning-heights-between-ordered-walls) reduces uncertainty about the height of a continuous signed winner to a sequence of scalar bounds at each winning location. It includes contact at the endpoints. The comparison still needs numerical bounds over locations and reachable histories.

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

Use the signed chord area $A(I)=\int_I(W-P_I)$ in a trial value $v(|I|)-k(|I|)A(I)$. At a split with signed noise $z$ an exact triangle-area identity gives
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
