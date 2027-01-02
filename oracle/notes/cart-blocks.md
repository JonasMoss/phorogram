# A middle-half CART split loses to two equal bins

*By an AI agent. The bound 3.001 is in Lean, on the Brownian path ([`local_blocks`](../lean/MiddleCut/Local.lean)) and for samples ([`middle_half_sample`](../lean/MiddleCut/Sample.lean)). The optimal equal width and the deterministic depth bounds are also in Lean. The bound 3.006 without merging is in Lean only in bridge coordinates. No human has read this.*

A fixed midpoint is available to CART. Let it compare **every** fraction from $1/4$ to $3/4$, then give an oracle the power to undo the winning cut. At the scale where the midpoint makes two optimal bins, the expected cost still goes up. This happens with both endpoints excluded and with the exact continuum of cuts.

The restriction is on the generations where CART chooses the cuts. We allow any fixed tree above the blocks and perfect pruning of the entire tree. Each block gets one CART cut. A [second note](cart-two.md) treats unrestricted depth inside each block (Lean, conditional on three numerical bounds). Growth from one long root is still open. See [the recursive problem](#the-recursive-problem) below.

## Matched blocks

In the [local model](cart.md) the cost of an interval $I$ is
$$b(I)+\frac{W(I)^2}{|I|},\qquad b(I)=|I|^3/12,$$
where $W(I)$ is the Brownian increment. The mean cost per length of fixed equal bins is $h^2/12+1/h$. It is minimized at $h=\sqrt[3]6$. Write $L=2h$. Two fixed bins in a block of length $L$ cost **3 in expectation**, or $3/L=(3/4)^{2/3}$ per length.

**Theorem.** Take $k\ge1$ consecutive blocks of length $L$. Inside each block cut at the largest squared empirical contrast in the middle half. Allow any measurable choice of ties. Prune with the truth and the entire path known.

* With the block boundaries retained, the expected cost exceeds $3.006k$.
* Even allowing any disjoint groups of two or more consecutive whole blocks to become single leaves, the expected cost exceeds $3.001k$.

Thus the second conclusion holds for every pruning of every upper tree having these blocks at a common frontier. No restriction on the balance of that upper tree is needed. In particular this gives a strict gap on arbitrarily long intervals.

### The price of winning the empirical contest

Use the sign of the Brownian bridge for which positive noise adds to the signal. Write $T(p)=2B(p)$ for twice that unit bridge and $s(p)=2\sqrt{p(1-p)}$. The signed standardized noise is $Z_p=T(p)/s(p)$ and the signal is $\sqrt3\,s(p)$ since $L^3=48$. The winning fraction maximizes
$$D(p)^2=(\sqrt3\,s(p)+Z_p)^2.$$
Write $s,z$ for the winning scale and noise. The standardized whole-block increment is $X$. By the split identity, the cost before splitting is $X^2+4$ and after splitting it is $X^2+4-3s^2+z^2$. With perfect pruning it is
$$X^2+1+R,\qquad R=\min(3,3-3s^2+z^2).$$

Here is a way to avoid the law of the winning location. If $M=\sup_p |D(p)|$, then
$$R\ge H(M),\qquad H(y)=\min(3,(y-\sqrt3)_+^2).$$
For $0\le u\le3$ it suffices that $T(p)\ge\sqrt{u+1/6}$ **anywhere** in the middle half to force $H(M)\ge u$. Indeed on $\sqrt3/2\le s\le1$,
$$[s\sqrt u+\sqrt3\,s(1-s)]^2\le u+1/6.$$
Subtract the left side from the right and multiply by $1+s$. The result is
$$(1-s)((1+s)\sqrt u-s^2\sqrt3)^2+(1+s)/6-3s^2(1-s)\ge0.$$
The last two terms together are positive and increasing from $s=0.866$ to 1. This proves the claim by dividing by $s$. Only a one-sided crossing was used, although the score is squared.

### Brownian crossing

Write the two endpoint values of $T$ at fractions $1/4,3/4$ as $A+D_0,A-D_0$. Their variances are $3/4$ and covariance $1/4$. Thus $A,D_0$ are independent centered normals of variance $1/2,1/4$. Given $A=a,D_0=d$, the conditional middle segment has the representation
$$p=\tfrac14+\frac{t}{2(2+t)},\qquad
T(p)=\frac{a+d+(a-d)t/2+W_0(t)}{1+t/2},\qquad t\ge0,$$
with independent standard Brownian motion $W_0$. Indeed the conditional mean is linear, and with $v=t/(2+t)$ the noise covariance at $v\le v'$ is $2v(1-v')$, as required for twice the bridge over half the interval. The other endpoint is the continuous limit.

A crossing of $x$ occurs if Brownian motion with drift $(a-d-x)/2$ hits $x-a-d$. If the starting endpoint already reaches $x$, the probability is one. For a positive target and nonnegative drift it is also one. Otherwise the hitting probability is
$$\exp\{-(x-a-d)(x-a+d)\}\ge \exp\{-(x-a)^2\}.$$
This final bound works in all cases. Integrating in $a$ by completing the square gives $e^{-x^2/2}/\sqrt2$, uniformly in $d$. Consequently
$$E R\ge E H(M)\ge \int_0^3\frac{e^{-(u+1/6)/2}}{\sqrt2}\,du
=\sqrt2\,e^{-1/12}(1-e^{-3/2})>1.006.$$
This proves the first bound. In particular there is no independence assumption about the winning noise and the cut.

### Pruning above the blocks

Charge each block $\min(12,X^2)+1+R$. This is at most 16. A merged leaf of $j\ge2$ blocks costs at least $4j^3\ge16j$ in bias alone, enough to cover all its charges. Outside merges the charge is at most the perfectly pruned cost.

For a standard normal $X$, $E\min(12,X^2)>0.995$. In fact, for $x^2>12$ set $t=\sqrt{12}|x|-12$. Then $x^2-12=2t+t^2/12\le1+t+t^2/2\le e^t$. The expected excess is at most $2e^{-6}<0.005$ by the normal moment generating function. Summing the charges proves the second bound. The numerical bounds here are conservative.

## Samples on the unit interval

**Corollary.** (Lean for 3.001 with blocks as described [below](#lean-scope-and-reproduction). Paper, not refereed, for 3.006 and for the limit of fixed midpoints.) Let $f$ be a positive $C^1$ density on $[0,1]$ with $|f'|$ bounded away from zero. Put
$$w=(f'^2/f)^{1/3},\qquad J=\int_0^1 fw,\qquad m=n^{1/3}.$$
Divide into $k_n\sim m\int w/L$ deterministic blocks of equal $w$-mass. Use the same $n$ independent observations for the empirical cuts and histogram heights. In each block choose a middle-half CART cut as specified below. For integrated squared error $\mathcal L$ of any pruning as in the theorem,
$$\liminf_n n^{2/3} E\mathcal L\ \ge\ \frac{3.001}{L}J.$$
Keeping every block boundary improves 3.001 to 3.006. Fixed midpoints give the limit $3J/L$. In particular for $f(x)=(a+bx)^2$ with $a+bx>0$, $b\ne0$ and $\int f=1$, $w$ is constant. Here the comparator really is equal bins. For general $f$ the comparator has locally optimal widths, and the block construction uses $f$.

**Cuts and normalization.** Let a block $I$ have width $r$, midpoint $x_i$, $f_i=f(x_i)$ and left fraction $I_p$. Use half-open cells with a common convention at boundaries. For a measure $Q$ set
$$D_Q(p)=\operatorname{sign}(f'(x_i))\sqrt{\frac n{r f_i}}\,
 \frac{pQ(I)-Q(I_p)}{\sqrt{p(1-p)}}.$$
For the empirical measure $P_n$, $D_{P_n}^2$ is the empirical least-squares gain in units of $f_i/n$. Require the selected absolute contrast $|D_{P_n}|$ to be within a deterministic $o(1)$ of its supremum, uniformly in the blocks. This includes exact maxima when attained. For a step function with a missing one-sided limit one can use a measurable approximate maximizer. One can also use deterministic fraction grids of vanishing mesh, taking competitors from the grids in the proof.

**Proof.** Uniformly in blocks and middle-half fractions,
$$mrw(x_i)=L+o(1),\quad b_i=\frac n{f_i}\int_I(f-\bar f_I)^2=4+o(1),\quad D_P(p)=\sqrt3\,s(p)+o(1),$$
where $P$ has density $f$. These follow from the uniform first-order expansion of $f$, since $nr^3 f'(x_i)^2/f_i\to48$. For $X_i=\sqrt{n/(r f_i)}(P_n-P)(I)$, the unsplit cost in units $f_i/n$ is $X_i^2+b_i$. Splitting changes it by
$$(D_{P_n}(p)-D_P(p))^2-D_P(p)^2.$$
This follows by decomposing squared error into projection bias and squared errors of bin masses. The formula holds pathwise at the chosen cut.

Fix finitely many competing fractions $F$ in the middle half. Put $M_{i,F}=\max_{p\in F}|D_{P_n}(p)|$. By the same triangle inequality as above, keeping or undoing the winner costs at least
$$X_i^2+1+H(M_{i,F})-o(1).$$
The error is uniform even for large random contrasts because the capped function $H$ is Lipschitz. On grids use nearest allowed points for $F$.

For any sequence of blocks, the centered contrasts on $F$ converge jointly to $(Z_p)_{p\in F}$, and $X_i$ converges to a standard normal. Indeed each summand is $O((nr)^{-1/2})$, hence infinitesimal with Lindeberg's condition, and $P(I_p)/(rf_i)\to p$. The covariance of the centered unstandardized bridge coordinates tends to $\min(p,q)-pq$ by the multinomial formula. This proves the claimed limits along every sequence, so expectations of bounded continuous tests converge uniformly in the blocks. The same calculation gives $E X_i^2=1+o(1)$. Take increasing finite sets dense in the middle half. By continuity of the limiting bridge and bounded convergence the limiting expectation of $H(M_{i,F})$ increases to $E H(M)$. There is no need to transfer an argmax.

For merges, use the clipped charges above multiplied by $f_i/n$, replacing $R$ by $H(M_{i,F})$. A merged leaf spanning $j\ge2$ blocks has bias in units of $1/n$ at least $(16-o(1))\sum f_i$ over those blocks, uniformly in $j$. For bounded $j$ this follows from the same local expansion, giving $(4j^2+o(1))\sum f_i$. For large $j$ each block has width at least $c/m$ and the bias on an interval of width $r'$ is at least $(\inf |f'|)^2(r')^3/12$ by the double-integral formula for variance. Thus $n$ times the bias grows at least as a constant times $j^3$, while $\sum f_i\le j\max f$. These bounds apply to any data-dependent merges. Now sum, use $\sum_i f_i/m\to J/L$, take the lower limit in $n$ and then exhaust the competing fractions. The midpoint comparison follows from the same split identity and the convergence of the contrast second moment given by the covariance calculation. $\square$

## The recursive problem

For a given grown tree, exclude the whole-root noise. Define $K_0(I)=0$ and
$$K_{d+1}(I)=\min\{b(I),Z_I^2+K_d(I_l)+K_d(I_r)\},$$
where $Z_I$ is the signed noise at the CART winner. This gives **free refinement at the frontier**. If $K$ is the infimum over finite prunings, then pathwise
$$K_d(I)\le K(I)\le K_d(I)+(7/16)^d b(I).$$
For the lower bound, a frontier subtree can only add nonnegative cost. For the upper bound stop at every surviving frontier node. The child biases sum to at most $7/16$ of the parent bias. No bridge law for the children is needed for these inequalities.

For one fresh block of length $L$, a sufficient inequality for **unlimited depth** is just
$$E\min\{4,Z^2+\min(4p^3,Z_l^2)+\min(4(1-p)^3,Z_r^2)\}>2.$$
The root noise supplies the other unit. The noises on the right are at the child winners, with the same Brownian path used throughout. The [two-generation calculation](cart-two.md) treats a fresh block (Lean, conditional on three numerical bounds). The long-root case remains, since the intervals found by earlier CART cuts need not have fresh bridges.

[Simulation](../sim/cart/README.md#whole-intervals-at-the-equal-bin-scale) from a single root of length $kL$, 4096 mesh cells per $L$. All entries include one unit of expected root noise **per tree** and are divided by $k$. There are no imposed interior boundaries. The benchmark is 3 in every row.

| $k$ | $d$ | $1+K_1$, per block | $1+K_d$, per block (SE) | Full mesh pruning, per block |
|---:|---:|---:|---:|---:|
| 1 | 2 | 2.648 | 3.449 (0.007) | 3.545 |
| 2 | 3 | 1.421 | 3.401 (0.010) | 3.498 |
| 4 | 4 | 0.645 | 3.313 (0.010) | 3.386 |
| 8 | 5 | 0.284 | 3.270 (0.010) | 3.331 |
| 16 | 6 | 0.132 | 3.278 (0.010) | 3.332 |
| 32 | 7 | 0.063 | 3.259 (0.010) | 3.309 |

For $k=1$ the mesh stump costs 3.673 (0.006). Giving away the whole subtree after the first split loses too much. After two generations there appears to be room. The simulation does not certify the expectation or the passage to continuous cuts. The depth error above is for a fixed tree, and says nothing about changing the set of candidate cuts.

## Lean scope and reproduction

Run from the repository root.

```
lake build HaarRisk.CartTwo HaarRisk.CartLong HaarRisk.CartFinite HaarRisk.CartLocal HaarRisk.CartRecovery HaarRisk.CartWindow HaarRisk.CartCancel HaarRisk.CartTilt HaarRisk.CartAlign HaarRisk.CartBranch HaarRisk.CartAnchor HaarRisk.CartGrid HaarRisk.CartSweep HaarRisk.CartPeaks HaarRisk.CartAudit HaarRisk.CartSpine HaarRisk.CartShort HaarRisk.CartGate HaarRisk.CartSigned HaarRisk.CartWedge HaarRisk.CartMidpoint HaarRisk.CartLayers HaarRisk.CartParent HaarRisk.CartRanges HaarRisk.CartWallStep
lake env lean oracle/lean/CartCheck.lean
```

[CartCut](../lean/HaarRisk/CartCut.lean), [CartBridge](../lean/HaarRisk/CartBridge.lean) and [CartAverage](../lean/HaarRisk/CartAverage.lean) prove the deterministic implication, the drifted Brownian crossing and its integration. `middle_half` holds at every fixed endpoint difference. [CartCap](../lean/HaarRisk/CartCap.lean) and [CartBlocks](../lean/HaarRisk/CartBlocks.lean) prove the clipping and aggregation, culminating in `middle_half_blocks`. For each block the latter assumes a representation of the experiment with the independent center and Brownian innovation exposed. The folder below removes this assumption. [CartEqual](../lean/HaarRisk/CartEqual.lean) proves the optimal width and checks the direct comparison of the minimum of the stop and split costs against 1.002 times the best fixed equal-bin risk (`versus_equal`). [CartDepth](../lean/HaarRisk/CartDepth.lean) proves the pathwise bounds for arbitrary depth. [Axiom check](../lean/CartCheck.lean) covers the six main statements and the follow-up reductions.

**The full statement.** The folder [MiddleCut](../lean/MiddleCut/Sample.lean) proves the 3.001 bound without assumed coordinates.

* [`bridge_cross`](../lean/MiddleCut/Segment.lean): the crossing probability is at least $e^{-x^2/2}/\sqrt2$ for the Wiener path itself.
* [`peak_mean`](../lean/MiddleCut/Peak.lean): already for finitely many competing fractions $E\,H(M)>1.006$.
* [`local_blocks`](../lean/MiddleCut/Local.lean): for $k$ blocks there is one integrable $B$ with mean at least $3.001k$ that is at most the cost of every pruning, on every path and for every largest cut. No measurable choice of the cut is needed.
* [`middle_half_sample`](../lean/MiddleCut/Sample.lean): the same for samples, with mean at least $\frac{3.001}{L}Jn^{-2/3}$ for all large $n$. The gain may be $\delta_n/n$ below the largest, with $\delta_n\to0$. Such cuts exist for every sample ([`nearBest_exists`](../lean/MiddleCut/Example.lean)).
* [`square_sample`](../lean/MiddleCut/Example.lean): all hypotheses hold for $f(x)=\frac37(1+x)^2$ with equal blocks.

Differences from the paper proof. The blocks are described by $nf'^2\rho^3/f\to48$ uniformly instead of equal $w$-mass. That equal $w$-mass gives this is on paper. The Gaussian limit comes from the Hungarian coupling of the empirical distribution, not from Lindeberg's theorem. Long merges follow from merges of two and three blocks, since the bias is superadditive. The limit $3J/L$ for fixed midpoints and the bound 3.006 for samples are not in this folder. The [axiom check](../lean/MiddleCut/Check.lean) is clean.
