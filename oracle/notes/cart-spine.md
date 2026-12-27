# Deterministic integration along one branch of CART

*Brownian model. Research draft. The required starting lower sum remains open.*

For a strict gap in the [single-root problem](cart-status.md#one-long-root), it suffices to show
$$
  B(R)\ge 3.040\qquad(2^{20}\le R\le2^{21}).
$$
Here $B$ is the original [capped score](cart-local.md#2-a-bounded-quantity-along-one-branch). Given the [audited doubling estimate](cart-audit.md), this would give $LC(R)\ge3.000117$ for every $R\ge2^{20}$. Recovering the larger gap in the audit would require 3.08. Neither target is claimed here. The [randomized test](cart-peaks.md) retains its original threshold and interpretation.

## 1. Omit the sibling

Choose a uniform location independently of the root of length $R$. Follow the nested intervals $I_j$ containing it, starting at $I_0$. Write $l_j=|I_j|$, $p_j$ for the fraction of the winning cut from the left, and $z_j$ for its standardized noise. Set
$$
 G_j=l_j^3p_j(1-p_j)/4,\qquad S_j=(G_j-z_j^2)_+,\qquad
 w_j=1_{[L/16,16L]}(l_j)\frac{L}{l_j}\min(z_j^2,G_j+S_{j+1}).
$$
The [two-child formula](cart-branch.md#3-lower-charges-with-uncertain-children) has the additional nonnegative saving from the sibling. Thus this costs only one search per level and gives a pointwise lower bound even **before** applying the cap. The next cut is needed even if the child has already left the charged band.

Only indices 0 through 55 can contribute since $2^{21}(3/4)^{56}<3.63/16<L/16$. Pay each level its increase in the capped total,
$$
 c_j=\min\left(w_j,\left(8-\sum_{i<j}w_i\right)_+\right),
 \qquad B(R)\ge E\sum_{j<56}c_j .
$$
For $c_j$ one needs only $j+2$ cut locations and noise values, and the $j+1$ intervening turns. One can stop a prefix as soon as the sum reaches 8. This gives at most 114 continuous cut variables, plus the work of evaluating one-dimensional transition kernels. The number of possible histories can still be large.

The [short-interval estimate](cart-short.md) allows stopping at length 0.67 with a terminal payment determined by length. This reduces the maximum to 52 cuts.

## 2. A finite lower sum

At each depth separately take any finite set of disjoint boxes of prefixes. They may cover only part of the law. If $m_{ji}$ lower bounds a box probability and $v_{ji}\ge0$ lower bounds its payment, then
$$
 B(R)\ge \sum_{j<56}\sum_i m_{ji}v_{ji}.
$$
One can take $v_{ji}=\min(w_j^-,(8-\sum_{k<j}w_k^+)_+)$ using **upper** bounds on past expenditure. Boxes at different levels may overlap completely. Coarser prefixes can contribute even if further integration below them is abandoned. Uniform bounds on each of a covering set of closed length intervals would suffice.

[CartSpine.lean](../lean/HaarRisk/CartSpine.lean) checks the one-child charge, depth cutoff, capped payments, finite lower sum under box hypotheses and the conditional implication at 3.040. The [mesh comparison](../sim/cart/spine/README.md) found a cost of about 0.032 to 0.034 in mean score for dropping the sibling. Those trials used shorter roots. They give no deterministic bounds or certified approximation to the starting octave.
