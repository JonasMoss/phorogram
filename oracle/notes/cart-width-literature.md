# Adaptive histograms and the cost of greedy splits

Read alongside [Can pruning repair a histogram tree?](../note/cart-width.pdf).

The distinction that matters is which partitions are still available after seeing the data. Suppose a first split at 0.5 is followed by splits at 0.3 and 0.8. A grid coarsening can keep 0.3 and 0.8 while dropping 0.5. A pruning cannot. A theorem about the best pruning measures this restriction even if the statistician knows the density at pruning time.

## Sources and scope

This is a focused comparison based on the repository's [review of placement](../../splines/notes/literature-histograms.md), [page-specific review of histogram selection](../../literature/irregular-count/README.md) and [tree review](split-literature-trees.md). External full texts were inaccessible during this pass. Page references below are from those reviews. The Ram and Gray paper is an additional bibliographic lead. Verify the algorithms and exact theorem statements in the originals before asserting priority.

| Question | Reference | Relevance |
|---|---|---|
| Can ideal unequal bins improve the leading constant? | [Kogure 1987](https://doi.org/10.1214/aos/1176350490), Theorem 1 and Proposition 2, pp. 1024–25. [Kogure 1989](https://www.jstage.jst.go.jp/article/sugaku1947/41/3/41_3_237/_pdf), Theorems 3–5 | Optimal advance placement and an earlier data-driven construction. Credit the functional J here. |
| Can data-dependent partition estimates be consistent? | Lugosi and Nobel (1996), Theorem 1 | General consistency conditions. A divergent ratio to the cube-root benchmark in squared loss can coexist with consistency. |
| How should one charge for searching many partitions? | Castellan (1999), report 99.61, Theorem 3.2 and p. 14. [Birgé](https://arxiv.org/abs/0808.1416), pp. 10, 17 | Weighted model selection and grid coarsenings. Check the loss function and the collection before comparing rates. |
| Can we select between equal and unequal widths? | [Rozenholc, Mildenberger and Gather 2010](https://doi.org/10.1016/j.csda.2010.04.021), [report](https://www.econstor.eu/bitstream/10419/41047/1/60804363X.pdf), pp. 9, 12, 16 | Combined penalized likelihood. A computational cap on the number of bins in a finest partition does not imply a lower bound on each width. |
| How close is a selector to the best fitted model? | [Lerasle 2012](https://doi.org/10.1214/11-AIHP425), Corollary 4.1. [Arlot and Lerasle 2016](https://jmlr.org/papers/volume17/14-296/14-296.pdf), §6.1 | Same samplewise squared-loss oracle idea. The available collection matters. Even exact oracle performance may be poor on a particular grown tree. |
| Can we recover a small number of genuine steps? | [Li, Munk, Sieling and Walther 2020](https://www.gwalther.su.domains/esshist.pdf), Theorem 6 | The essential histogram uses multiscale constraints. A piecewise constant target falls outside the nonconstant smooth-density result. |
| What is closest algorithmically? | P. Ram and A. G. Gray, *Density estimation trees*, KDD 2011 | Greedy squared-error density trees and pruning. Check the precise split grid, support, leaf sizes and validation rule before transferring any statement. |
| Were bad end cuts known? | [Cattaneo, Klusowski and Tian](https://arxiv.org/abs/2211.10805) | Close precedent for end cuts and pointwise regression-tree behavior. The proposed result concerns integrated density error simultaneously over all prunings. |

## What could be worth publishing

Lead with the width-or-count equivalence for midpoint density trees and the contrast with a fixed relative child count. Make the rate claim for a fixed positive nonconstant smooth density. The lower bound allows a different pruning for every sample with access to the truth. It assumes the same empirical heights used to grow the tree. Honest refitting, moving cuts, forests and global segmentation remain distinct questions.

A useful numerical benchmark should separate three effects. Compare the best deterministic irregular design with equal widths, the samplewise oracle on a flexible grid with the samplewise oracle on a tree, and the latter with a practical pruning. Include a strongly localized slope as well as the linear density. Almost no improvement is available from advance placement on the linear example.
