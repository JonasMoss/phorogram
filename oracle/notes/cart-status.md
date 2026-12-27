# CART and Kakutani histograms — research status

**The open question** is whether middle-half CART grown from one long interval loses to optimal equal bins even with perfect pruning. We have a Lean comparison for one split on a fresh block and a computer-assisted draft for arbitrary depth on that block. A node selected by earlier CART cuts need not have the same noise law as a fresh block. A [joint randomized test](cart-peaks.md#5-outcome) has now passed over the full starting octave for one long root. The deterministic long-root inequality remains open.

## What the bounds say

In the Brownian model the best equal width is $h=\sqrt[3]6$. A fresh block has length $L=2h$ and costs **3** in expectation when bisected. The table gives total expected cost per block including the common root noise. Divide by $L$ for the risk constant. CART tests every fraction in $[1/4,3/4]$. Perfect pruning may use the truth and the whole path, but must keep the locations of retained cuts.

| Growth inside each prescribed block | Keep block boundaries | Allow merges of whole blocks | Evidence |
|---|---:|---:|---|
| One CART split, kept or undone | ≥ 3.006 | > 3.001 | [Lean in bridge coordinates](cart-blocks.md#lean-scope-and-reproduction) |
| Arbitrary depth | ≥ 3.020 | ≥ 3.015 | [Computer-assisted draft](cart-two.md), awaiting independent review |

The second argument gives a sharper bound even though the oracle has more options. The first bound was conservative. The key step is to keep the noise cost of the first two generations and allow free refinement below them. The draft bounds the expected savings over stopping by $0.024+1.371+0.585=1.980$. Subtracting from 4 and restoring one unit of root noise gives 3.020.

The [sample corollary](cart-two.md#4-samples-with-deterministic-starting-blocks) assumes a positive $C^1$ density with slope bounded away from zero. Starting blocks have equal mass under $(f'^2/f)^{1/3}$. For a squared positive affine density these are equal widths. In general the construction uses the density.

## One long root

A [paper argument awaiting review](cart-long.md) couples a tree of length $2R$ with two independent trees of length $R$. The mean cost per length approaches a continuous function of $\log_2 R$ with period one. The random cost per length concentrates around that same profile. To prove a strict gap we need its **minimum** over a full period to exceed $3/L$. Its variation with phase could be zero.

[Eight starting lengths](../sim/cart/README.md#one-root-across-a-doubling-of-length) from $128L$ to just below $256L$ gave full mesh pruning estimates of 3.276 to 3.323 per $L$ at roughly 4096 cells per $L$. These are simulations. The gap to 3 needs a quantitative bound for the continuum and control of the remaining doublings.

A [branch calculation](cart-local.md) gives a smaller target. Lean verifies that the local charges on any selected nodes sum to at most every pruning cost. On paper it suffices to bound the expected score of a branch through a uniform point. The score lies in $[0,8]$. [Finer-mesh means](../sim/cart/README.md#charges-along-a-branch) ran from 3.142 to 3.222.

**Recovery after disagreement.** A [new paper argument](cart-recovery.md) carries forward the exposed end strips and the total increment of the intervening gap. Repeated matching attempts give an $O_\alpha(R^{-\alpha})$ error in the mean profile and the same bound on the variance for every $0<\alpha<1$. This covers both the optimal risk and the spatially averaged capped score. [In a localized mesh experiment](../sim/cart/README.md#recovery-after-a-disagreement), 2,486 of 25,000 pairs had a cut mismatch in the first three steps. Just 23 of those remained unmatched at level 12.

**Cancellation on a common window.** A [one-pass proof draft](cart-cancel.md) couples both exterior totals together and compares the slopes of the two CART scores at their winning heights. The [local calculation](cart-window.md) integrates over the first height to keep its dependence on the Brownian path. The proposed errors in the limiting mean profiles are $O((\log R)/R)$ for the capped score and $O((\log R)^{5/3}/R)$ for the optimal risk.

In [single-pass simulations](../sim/cart/README.md#one-pass-with-shared-totals) at 12 levels on the finer mesh, 28 of 50,000 pairs failed to match. Eleven failed at the last shift, and another eleven retained an original endpoint. These simulations use a fixed terminal scale and localized searches.

**Final alignment.** A [new draft](cart-align.md) uses [Gaussian integration by parts](cart-tilt.md) to bound the probability of a change of winner directly under the conditional bridge law. This lets the branch run three more levels and reduces the charge for the final shift alone to $4.86T/R$, with $64(\log_2 R)^{1/3}\le T<128(\log_2 R)^{1/3}$. The bounds for the entire branch still have a logarithmic term from earlier comparisons.

| Budget over all future doublings | Earlier one-pass cutoff | With the tilt estimate |
|---|---:|---:|
| 0.0003 in the capped mean | $2^{42}$ | $2^{28}$ |
| 0.002 per $L$ in the full risk | $2^{46}$ | $2^{31}$ |

**Surviving gaps.** The [audit](cart-audit.md) reduces the capped-mean budget from 0.062 to $41820/1048576<0.040$ from physical length $2^{20}$. The next exterior increment has a known conditional second moment before testing whether the two trees agree. Discarding failed histories can only decrease the integral of its square. This sharpens the coupling estimate, and keeping the dyadic terminal length saves more when summing over scales. A certified lower bound of **3.08 throughout $[2^{20},2^{21}]$** for the capped mean would suffice. The [finite test](cart-finite.md) for the full risk and the continuum lower bound on the capped score both remain open.

**Testing the starting octave.** An [adaptive branch calculation](cart-branch.md) reuses one Brownian path for ancestor and child searches. It bounds the contribution of unresolved regions from below. [Floating-point pilots](../sim/cart/branch/README.md) gave means of 3.183 to 3.233 at four physical lengths $2^{20+j/4}$, $0\le j<4$, with standard errors about 0.026. [CartBranch.lean](../lean/HaarRisk/CartBranch.lean) checks the underlying deterministic cell and charge comparisons. These trials do not establish the mean at any length.

A [phase comparison](cart-grid.md) reduces coverage of the starting octave to 262,145 sites for the capped score. The [fixed-length test](cart-anchor.md) rejected $B(2^{20})\le3.08$ with a mean lower score of 3.154792 in 16,384 fresh trials. The test has a false positive bound of 0.0001 under the listed assumptions. [CartAnchor.lean](../lean/HaarRisk/CartAnchor.lean) verifies the statistical implication. The sampling and rounding analysis requires independent review. This experiment supplies evidence at the first site only.

**Intervals of lengths.** The [shared-path sweep](cart-sweep.md) divides the starting octave into 4096 closed intervals of width 256. Brownian scaling changes just the drift parameter in the reference score. One path can bound many lengths, splitting the search where competing peaks matter. In a floating-point pilot over the full octave, 576 paths gave interval means of 3.131 to 3.340 with marginal standard errors up to 0.075. These exploratory data leave the minimum unresolved. [CartSweep.lean](../lean/HaarRisk/CartSweep.lean) checks the scaling and witness comparisons, the joint test for a continuum of lengths, and the conditional gap above 3.018 given the full interval bounds and the doubling estimate.

**Full octave result.** All 4096 closed intervals passed the [joint randomized test](cart-peaks.md#5-outcome). The [first 128](cart-sweep.md#6-recorded-result-and-remaining-scope) and the [remaining 3968](../sim/cart/branch/README.md#recorded-octave-decision) each used 16,384 fresh paths. The lowest sample mean was 3.157071. The second part passed at the first of two allowed looks. Under the stated assumptions this rejects the existence of any $R\in[2^{20},2^{21}]$ with $B(R)\le3.08$ at level 0.0001.

If $B\ge3.08$ there and the sharper alignment estimate holds, then $LC\ge3.04011734$ for every $R\ge2^{20}$. This would put the optimally pruned CART cost **more than 1.33% above the equal-bin benchmark**. [CartPeaks.lean](../lean/HaarRisk/CartPeaks.lean) checks the decision rule. [CartAudit.lean](../lean/HaarRisk/CartAudit.lean) checks the stronger conditional risk implication. The statistical evidence does not establish the deterministic expectation inequality or validate the probability model, numerical implementation or sample transfer.

**Deterministic route.** For the sign alone, 3.040 on the starting octave suffices under the audited doubling estimate. The [one-branch calculation](cart-spine.md) omits the sibling's saving and credits capped payments on successively longer prefixes. A [short-interval argument](cart-short.md) stops the search at 0.67 and prices the terminal interval by length, with an expectation allowance of 0.000077. The resulting sufficient target is **3.0401 for the modified mean**, with at most 52 cuts. The [mesh pilots](../sim/cart/spine/README.md) gave 3.097 to 3.158 on shorter trees.

The [prefix probability draft](cart-spine.md#3-a-probability-calculation-for-a-prescribed-prefix) uses Brownian bridges between successive cut locations, keeping the constraints of every relevant ancestor. The [quadrature checks](../sim/cart/spine/README.md#conditional-mass-check) are approximate. A [rational lower sum](cart-central.md) through 16 or 17 near-midpoint cuts gives only about $1.29\cdot 10^{-37}$. Capturing enough of the earlier split distribution to reach the target remains open.

**Direct test on short trees.** A [second paper reduction](cart-gate.md) bypasses the starting octave and all later comparisons between trees. It would give $LC(R)>3.0005$ for every $R>96$ from a uniform bound of 3.001 on a bridge with at most two inherited upper constraints. The terminal lengths are 32 to 96 and at most 18 cuts on one branch are needed. The [contact limit](cart-contact.md) removes the strip and pin parameters. It suffices to count payments through eight cuts and drop any unfinished subtrees if that shorter score clears the same threshold. In [47 mesh runs](../sim/cart/gate/README.md) the lowest eight-cut mean was 3.123. That state gave 3.176 on a finer mesh. The uniform expectation inequality remains open.

**Deterministic lower sums.** A [signed auxiliary tree](cart-signed.md) gives a first uniform lower bound of 0.2953 on the eight-cut contact mean, improving to 0.4634 at length 33. Applied directly to full pruning, the paper argument gives $LC(R)\ge0.6028$ for every $R\ge1.5$. The [integer calculation](../sim/cart/gate/README.md#reproducing-the-uniform-lower-sums) bounds continuous searches. The estimates are far short of the equal-bin benchmark of 3. A [two-test alternative](cart-signed.md#6-a-sharper-integral-using-the-height-of-the-negative-peak) retains the height comparison with the competing negative peak. It gave means of 3.111 to 3.309 in [12 paired mesh runs](../sim/cart/gate/README.md#where-the-uniform-bound-loses-credit). Its continuum integral is open.

## What to verify next

1. Review [equation (1)](cart-two.md#2-a-one-sided-parent-boundary-and-a-two-sided-child-boundary), especially the limiting cell argument and how the parent constraint changes the child bridge.
2. Reproduce the [upper sums and error bounds](../sim/cart/two/README.md). The root and child bounds use different grids. The two reported sums were 1.369873011 and 0.584291245. Repeating the calculation reproduced the displayed digits.
3. Formalize the probability and numerical steps. [CartTwo.lean](../lean/HaarRisk/CartTwo.lean) checks the pruning reduction, the finite sum over child score bounds and the final comparison **assuming** the three expectation bounds. The sample transfer is on paper. From the repository root run

   ```sh
   lake build HaarRisk.CartTwo HaarRisk.CartLong HaarRisk.CartFinite HaarRisk.CartLocal HaarRisk.CartRecovery HaarRisk.CartWindow HaarRisk.CartCancel HaarRisk.CartTilt HaarRisk.CartAlign HaarRisk.CartBranch HaarRisk.CartAnchor HaarRisk.CartGrid HaarRisk.CartSweep HaarRisk.CartPeaks HaarRisk.CartAudit HaarRisk.CartSpine HaarRisk.CartShort HaarRisk.CartGate HaarRisk.CartSigned
   lake env lean oracle/lean/CartCheck.lean
   ```

4. Check the [lattice jump estimate](cart-jumps.md), the marginal bridge laws under adaptive exposure and the two-address argument in [the recovery proof](cart-recovery.md). [CartRecovery.lean](../lean/HaarRisk/CartRecovery.lean) checks contraction from the two block bounds and the tail arithmetic.
5. Check [the height density envelope](cart-window.md#3-integrating-over-the-height) and [the last alignment step](cart-cancel.md#5-summing-over-histories). [CartWindow.lean](../lean/HaarRisk/CartWindow.lean) and [CartCancel.lean](../lean/HaarRisk/CartCancel.lean) verify deterministic comparisons and budget arithmetic under the stated bounds. The original one-pass proof uses this envelope.
6. Review the [Gaussian tilt argument](cart-tilt.md) and its [application to the conditional bridge](cart-align.md#3-a-tilt-bound-under-the-actual-conditional-law). This route bypasses the lattice tie count and height density envelope. [CartTilt.lean](../lean/HaarRisk/CartTilt.lean) and [CartAlign.lean](../lean/HaarRisk/CartAlign.lean) check finite sum identities, deterministic inequalities and a conditional gap certificate. The main numerical target is a certified continuum lower bound throughout an octave at a feasible length.
7. Check [the surviving-gap argument](cart-audit.md#3-the-surviving-gap) against the conditional bridge law at each fixed address. Lean checks the survival step given that law's second moment. Review the marginal path construction and the use of the good event when averaging addresses.
8. Reproduce the [rational checks and guarded fixtures](../sim/cart/branch/README.md#checks-without-drawing-new-paths). Review the [sweep enclosures and numerical allowances](cart-sweep.md#5-numerical-assumptions-and-checks). Review the [new sign comparisons and propagation across histories](cart-peaks.md#2-sharing-the-peak-search), and check the random input and floating-point assumptions independently. A deterministic replacement for the randomized mean test remains open.
9. Review the [fixed-grid tube bound](cart-short.md#3-a-fixed-grid-of-tests) and the simultaneous small-cell argument for the [prefix probabilities](cart-spine.md#justification-for-inner-corridors). [CartShort.lean](../lean/HaarRisk/CartShort.lean) and [CartSpine.lean](../lean/HaarRisk/CartSpine.lean) check the numerical implications and lower-sum rules given the probability inputs. An effective deterministic calculation will need to integrate or bound whole groups of high-level histories.
10. Review the [exterior conditioning](cart-gate.md#3-which-ancestors-can-still-constrain-the-path) and [contact limit](cart-contact.md#4-why-a-pointwise-limit-suffices). Check the [signed-tree reduction](cart-signed.md) and integrate the two-test score across the possible boundary data. [CartGate.lean](../lean/HaarRisk/CartGate.lean) checks the finite-tree bound and the numerical implication assuming the probability estimates.

## Related results

* [Kakutani and fixed hierarchies](haar-risk-lean.md) allow arbitrary pruning of prescribed balanced cuts. The lower bound near 0.686 is per unit length. It does not apply directly to empirical CART. [Finite menus](tree-histograms.md) also allow a global oracle to choose split locations using descendants.
* [Global fitting and CART](../note/adaptive-trees.tex) studies price pruning. [Minimum widths and counts](../note/cart-width.tex) searches midpoints of observation gaps. [Mirror and continuous cuts](../note/cart-limits.tex) treats tied fractions and absolute width floors. These unrefereed drafts address other growth rules. An absolute width floor allows fractions close to the ends of long nodes.
* [Earlier CART results](cart.md) cover divergence when cuts approach the ends and the effect of a shrinking window around the midpoint. Neither argument settles the fixed middle half on long intervals.
