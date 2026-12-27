# CART and Kakutani histograms — research status

**The open question** is whether middle-half CART grown from one long interval loses to optimal equal bins even with perfect pruning. We have a Lean comparison for one split on a fresh block and a computer-assisted draft for arbitrary depth on that block. A node selected by earlier CART cuts need not have the same noise law as a fresh block.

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

The [finite test](cart-finite.md) gives a way to cover intermediate lengths and handle continuum cuts. The [explicit tail calculation](cart-tail.md) bounds all remaining doublings by 0.002 per $L$ starting at $2^{512}$ in physical length. That scale makes a direct computation impractical. A useful proof needs a much earlier cutoff or a different way of bounding the risk.

A [branch calculation](cart-local.md) gives a smaller target. Lean verifies that the local charges on any selected nodes sum to at most every pruning cost. On paper it suffices to bound a score in $[0,8]$ along the branch of a uniform point, uniformly in the starting phase. The [finer mesh](../sim/cart/README.md#charges-along-a-branch) gave means of 3.142 to 3.222. The outstanding step is to control the law of the selected branch down to the contributing lengths.

## What to verify next

1. Review [equation (1)](cart-two.md#2-a-one-sided-parent-boundary-and-a-two-sided-child-boundary), especially the limiting cell argument and how the parent constraint changes the child bridge.
2. Reproduce the [upper sums and error bounds](../sim/cart/two/README.md). The root and child bounds use different grids. The two reported sums were 1.369873011 and 0.584291245. Repeating the calculation reproduced the displayed digits.
3. Formalize the probability and numerical steps. [CartTwo.lean](../lean/HaarRisk/CartTwo.lean) checks the pruning reduction, the finite sum over child score bounds and the final comparison **assuming** the three expectation bounds. The sample transfer is on paper. From the repository root run

   ```sh
   lake build HaarRisk.CartTwo HaarRisk.CartLong HaarRisk.CartFinite HaarRisk.CartLocal
   lake env lean oracle/lean/CartCheck.lean
   ```

4. Check the translated Brownian interiors and the averaging over frontier addresses in [the coupling](cart-long.md#4-coupling-a-tree-to-a-forest). Seek a usable one-sided bound on [the cost corrections](cart-long.md#6-what-would-certify-the-sign) and certify [the finite octave test](cart-finite.md).

## Related results

* [Kakutani and fixed hierarchies](haar-risk-lean.md) allow arbitrary pruning of prescribed balanced cuts. The lower bound near 0.686 is per unit length. It does not apply directly to empirical CART. [Finite menus](tree-histograms.md) also allow a global oracle to choose split locations using descendants.
* [Global fitting and CART](../note/adaptive-trees.tex) studies price pruning. [Minimum widths and counts](../note/cart-width.tex) searches midpoints of observation gaps. [Mirror and continuous cuts](../note/cart-limits.tex) treats tied fractions and absolute width floors. These unrefereed drafts address other growth rules. An absolute width floor allows fractions close to the ends of long nodes.
* [Earlier CART results](cart.md) cover divergence when cuts approach the ends and the effect of a shrinking window around the midpoint. Neither argument settles the fixed middle half on long intervals.
