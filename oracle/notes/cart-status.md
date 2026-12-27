# CART and Kakutani histograms — research status

**The open question** is whether middle-half CART grown from one long interval loses to optimal equal bins even with perfect pruning. We have a Lean comparison for one split on a fresh block and a computer-assisted draft for arbitrary depth on that block. A node selected by earlier CART cuts need not have the same noise law as a fresh block.

## Long-root handoff

**Conjecture.** For a single long interval, does middle-half CART with perfect pruning have limiting lower normalized risk strictly above 3? The question remains open. The [paired-endpoint experiment](../sim/cart/paired/README.md) explains how to continue the calculation and locate the earlier local commits. The [recovery guide](../sim/cart/recovery/README.md) lists what survived and how to restore the files.

**Computer-assisted.** The last recorded full-pruning calculation at `d530ec2` gave $LC(R)>1.0590$ for every $R>0$ in the Brownian model including the common root noise. It uses one inherited line and 82 signed noise ranges. The probability arguments and numerical lower sums still need review. The Lean checks covered reductions and implications conditional on the numerical bounds. The later two-line experiment is separate.

## What the bounds say

In the Brownian model the best equal width is $h=\sqrt[3]6$. A fresh block has length $L=2h$ and costs **3** in expectation when bisected. The table gives total expected cost per block including the common root noise. Divide by $L$ for the risk constant. CART tests every fraction in $[1/4,3/4]$. Perfect pruning may use the truth and the whole path, but must keep the locations of retained cuts.

| Growth inside each prescribed block | Keep block boundaries | Allow merges of whole blocks | Evidence |
|---|---:|---:|---|
| One CART split, kept or undone | ≥ 3.006 | > 3.001 | [Lean in bridge coordinates](cart-blocks.md#lean-scope-and-reproduction) |
| Arbitrary depth | ≥ 3.020 | ≥ 3.015 | [Computer-assisted draft](cart-two.md), awaiting independent review |

The second argument gives a sharper bound even though the oracle has more options. The first bound was conservative. The key step is to keep the noise cost of the first two generations and allow free refinement below them. The draft bounds the expected savings over stopping by $0.024+1.371+0.585=1.980$. Subtracting from 4 and restoring one unit of root noise gives 3.020.

The [sample corollary](cart-two.md#4-samples-with-deterministic-starting-blocks) assumes a positive $C^1$ density with slope bounded away from zero. Starting blocks have equal mass under $(f'^2/f)^{1/3}$. For a squared positive affine density these are equal widths. In general the construction uses the density.

## What to verify next

1. Review [equation (1)](cart-two.md#2-a-one-sided-parent-boundary-and-a-two-sided-child-boundary), especially the limiting cell argument and how the parent constraint changes the child bridge.
2. Reproduce the [upper sums and error bounds](../sim/cart/two/README.md). The root and child bounds use different grids. The two reported sums were 1.369873011 and 0.584291245. Repeating the calculation reproduced the displayed digits.
3. Formalize the probability and numerical steps. [CartTwo.lean](../lean/HaarRisk/CartTwo.lean) checks the pruning reduction, the finite sum over child score bounds and the final comparison **assuming** the three expectation bounds. The sample transfer is on paper. From the repository root run

   ```sh
   lake build HaarRisk.CartTwo
   lake env lean oracle/lean/CartCheck.lean
   ```

4. For the long-root problem, track constraints inherited from ancestors. [Whole-interval simulations](../sim/cart/README.md#whole-intervals-at-the-equal-bin-scale) give a seven-generation lower estimate of 3.259 per block at length $32L$ on the finer mesh. This does not certify a continuum bound or a limit.

## Related results

* [Kakutani and fixed hierarchies](haar-risk-lean.md) allow arbitrary pruning of prescribed balanced cuts. The lower bound near 0.686 is per unit length. It does not apply directly to empirical CART. [Finite menus](tree-histograms.md) also allow a global oracle to choose split locations using descendants.
* [Global fitting and CART](../note/adaptive-trees.tex) studies price pruning. [Minimum widths and counts](../note/cart-width.tex) searches midpoints of observation gaps. [Mirror and continuous cuts](../note/cart-limits.tex) treats tied fractions and absolute width floors. These unrefereed drafts address other growth rules. An absolute width floor allows fractions close to the ends of long nodes.
* [Earlier CART results](cart.md) cover divergence when cuts approach the ends and the effect of a shrinking window around the midpoint. Neither argument settles the fixed middle half on long intervals.
