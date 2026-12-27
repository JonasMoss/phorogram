# A phase grid for the capped CART mean

*Brownian model. Conditional reduction on paper. The required grid of expectation bounds remains open.*

Use the [last alignment comparison](cart-align.md) and [branch score](cart-local.md). It would suffice to show
$$
 B(2^{20+k/262144})\ \ge\ 3.08,\qquad k=0,\ldots,262144. \tag{1}
$$
The first site is the subject of a [separate randomized test](cart-anchor.md). One test says nothing about the other sites on its own. Section 4 explains how to test the single joint claim.

## 1. Two close lengths

Let $2^{20}\le R\le R'\le 2^{21}$ and $\varepsilon=R'/R-1\le1.33\cdot10^{-6}$. We claim
$$
 |B(R')-B(R)|<0.017. \tag{2}
$$
The point is to spread the initial length discrepancy across centered cuts, keeping both exposed strips identical. An initially different strip would introduce an extra endpoint error.

Use $h=21,u=h^{1/3}<2.76,r=8u,w=1.01r$, and the same $n,T,s$ as in [the alignment proof](cart-align.md#2-shorter-terminal-intervals) using the shorter length $R$. Here $12\le n\le13$. Start at the two roots, without any extra split. Couple their **whole increments** maximally. Total variation costs at most $\varepsilon/4$, by integrating the variance derivative of the normal density from $R$ to $R'$ and using $E|Z^2-1|<1$ for standard normal $Z$. Initially the strips are empty. Use the good event $G$ with the oscillation estimate for $h=21$ on both paths, paying at most $2^{-126}$ for its complement.

The initial length difference is less than 3, hence both lengths are within $2r$ of the same nominal length. Up to the first failure the paired construction of the alignment proof applies. On a surviving history the incoming length discrepancy is exactly $d=\varepsilon s$. The remaining gap total and both exposed strips agree, so the strip increment and width discrepancies vanish. All shifts are zero except at the last step, when $|e|=\varepsilon T<0.01r$. The last success matches the lengths. There is no stale endpoint charge.

## 2. Budget

Use only observable checks in applying the step bounds. In particular $|D|/\sqrt s\le3.6\sqrt{21\cdot1.125}<17.5$. By [the joint draw estimate](cart-align.md#failed-draws) the total probability charge for drawing the windows and exterior totals is at most
$$
 13(0.8+1.15\cdot17.5)\varepsilon .
$$
By [the directional tilt estimate](cart-align.md#4-charge-the-shift-in-its-actual-direction) the total charge for disagreements in the winning coordinates is at most
$$
 4.45\varepsilon(0.574\cdot128u + 13.3\cdot0.3025u+0.92u).
$$
Indeed $\sum_s\sqrt{h/s}\le0.3025u$ and $r^2\sum_s1/s\le u$. Including the initial normals gives probability at most $1240\varepsilon$ of failure on $G$.

For both trees divide the terminal capped-score integral by the same $T$ and clip at 10. On $G$ the clips are inactive since each length is at most $T+2r$. Matched addresses give identical values. Fair address averaging gives the two expectations $B(R)$ and $(1+\varepsilon)B(R')$ up to the exceptional contributions, as in [the mean calculation](cart-align.md#6-from-matches-to-mean-bounds). Restoring the normalization costs at most $8\varepsilon$. Thus the absolute difference is at most
$$
 (10\cdot1240+8)\varepsilon +40\cdot 2^{-126}<0.017.
$$

## 3. Covering the octave

Every log length in the starting octave is within $1/524288$ of a site in (1). The relative discrepancy is at most $2^{1/524288}-1<1.33\cdot10^{-6}$ using $\log 2<0.694$ and $e^x\le1/(1-x)$ for $0\le x<1$. By (2), the starting octave would have $B>3.063$. The [remaining doubling budget](cart-align.md#1-bounds) is less than 0.062. Consequently (1) would imply a uniform lower bound strictly above 3.001 on $LC$ from $2^{20}$ onwards.

[CartGrid.lean](../lean/HaarRisk/CartGrid.lean) checks the error arithmetic, rounding to the nearest site and the conditional implication from grid bounds and interpolation and doubling estimates to a strict uniform gap. The Gaussian coupling, exponential comparison and the grid means are outside that proof.

## 4. One joint test

Require **every** fixed site to pass a valid level-0.0001 test of the corresponding null $B\le3.08$. If the desired uniform gap fails and the paper estimates hold, at least one particular site violates (1). Passing the entire grid requires a false positive at that site. Thus the probability of an erroneous **joint** conclusion is at most 0.0001, regardless of dependence between sites. This is the intersection–union principle, checked in Lean as `Grid.all_sites`. It does not justify selecting favorable individual results or rerunning failed sites until they pass.

This allows the same input streams to be shared across lengths. It leaves two practical challenges. The cost of independent searches at every site is substantial, and a procedure that usually passes at an individual site may still have low probability of passing the entire grid. A [separate sweep](cart-sweep.md) reuses a reference path over closed intervals of lengths. It bypasses the grid interpolation step. The [joint randomized test](cart-peaks.md#5-outcome) has passed for the full octave. The deterministic bound remains open.
