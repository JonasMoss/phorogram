# Can a single branch witness the CART gap?

*Research proposal. Lean checks the pathwise inequality and the uniform-location average on a fixed tree. [The octave test](cart-peaks.md) gives randomized evidence in the Brownian model.*

Even the [improved full-risk cutoff](cart-align.md#1-bounds) is impractically large. A smaller target is to bound the expectation of a number in $[0,8]$ along the branch containing a uniform location. This still uses one tree grown from the whole Brownian root. Earlier cuts determine the branch, even when we assign those cuts zero cost.

## 1. What each node can charge

Use the [long-root model](cart-long.md). Subtract the common squared root noise. Write $b_I=|I|^3/12$, $z_I$ for the standardized noise at the winning cut, and $J,H$ for the children of $I$. Let $K_I=K(I)-(\Delta_I W)^2/|I|$ be the pruning infimum excluding that node's common noise. For a forced stop after $d$ more levels set
$$
 U_0(I)=b_I,\qquad
 U_{d+1}(I)=\min\{b_I,z_I^2+U_d(J)+U_d(H)\}.
$$
The proposed charge is
$$
 q_d(I)=\min\{z_I^2,\ b_I-U_d(J)-U_d(H)\}.
$$
At $d=0$ this takes the smaller of squared split noise and bias reduction. At $d=1$ each child can keep or undo one cut.

**For any subset of nodes in the fully grown tree, the sum of their charges is at most the cost of every finite pruning**, even if it stops above all those nodes. Indeed $K_I=\min(b_I,z_I^2+K_J+K_H)$, so
$$
 K_I-K_J-K_H=\min(z_I^2,b_I-K_J-K_H)\ge q_d(I)\ge0.
$$
Here $K\le U_d\le b$ and $b_J+b_H\le b_I$. Sum down the tree, discarding nonnegative terms. This works for arbitrarily selected subsets by monotone limits. The charges increase in $d$. No split independence enters.

[CartLocal.lean](../lean/HaarRisk/CartLocal.lean) proves the finite-sum statement directly for any depth, any selection predicate and any pruning. It bounds the sum both by $U_d$ and by the free-refinement lower value from [CartDepth](../lean/HaarRisk/CartDepth.lean). This avoids formalizing the infinite-tree infimum.

## 2. A bounded quantity along one branch

Let $L=2\sqrt[3]6$, let $X$ be uniform on $[0,R]$ independently of the tree, and take
$$
 Z_R=\min\left(8,\sum_{I\ni X,\ L/16\le |I|\le16L}
                  \frac{L q_1(I)}{|I|}\right).
$$
Conditional on the tree, $\Pr(X\in I)=|I|/R$. Thus $E Z_R\le L E K_{[0,R]}/R\le LC(R)$, where $C$ includes the common root noise. [CartAudit.lean](../lean/HaarRisk/CartAudit.lean) verifies this averaging step for a fixed grown tree, given the node inclusion probabilities. At most 20 nodes can contribute since $(3/4)^{20}<1/256$. For each one we need its cut and the two child cuts. Determining which nodes are reached still requires the ancestors.

A uniform bound $\liminf_{R\to\infty} E Z_R>3$ would prove the conjecture. The cap gives a concrete error budget. For example, if a reference branch has certified mean at least 3.12 and agrees with the true capped score outside an event of probability at most 0.01, the true mean is at least 3.04. These are targets. The [mesh experiment](../sim/cart/README.md#charges-along-a-branch) tests whether there is room for such a proof.

## 3. Comparing branches

Compare $E Z_{2R}$ and $E Z_R$ under the [translated-interior coupling](cart-long.md#4-coupling-a-tree-to-a-forest). As soon as all frontier ancestors exceed $16L$, matched frontier intervals contribute exactly the same integral over locations in both experiments. Their complements have equal total length. Thus the difference of the two spatial averages is at most **8 times the unmatched fraction of length**. In the forest the spatial average has the desired half-root expectation. On failure of the global oscillation event use the bound 8 as well. This removes the upper-tree pruning argument and the growing cost bound on failed addresses, but the existing probability estimates are still too loose.

The [recovery argument](cart-recovery.md) and [localized trials](../sim/cart/README.md#recovery-after-a-disagreement) pursue a different coupling along one or two sampled addresses. The quantitative target is the probability of losing agreement on the branch of a **uniform location**. A useful diagnostic is to record the first disagreement and whether its effect survives to the charged range. Both incoming endpoints can be replaced before the branch reaches that range. A successful proof needs to account for the inherited information when comparing later cuts. Restarting with a fresh Brownian bridge at a selected node would invalidate the calculation.

The [adaptive branch construction](cart-branch.md) controls this inherited information by sampling one common path on demand, with boxes for all previously selected endpoints.
