# Which families of bins admit a constant price?

Proposition 1, its likelihood version and the balanced trees are **Lean**: [`price_rate`](../lean/AllowedBins/Main.lean) and [`balanced_rate`](../lean/AllowedBins/Menus.lean). Proposition 2 is **Lean** for trees, [`sparse_fails`](../lean/AllowedBins/SparseMain.lean), but not for the smaller class with neighbouring ratios in $[1/2,2]$. Everything else is **Paper**, unless marked otherwise. An AI agent [refereed both propositions](../reviews/allowed-bins-referee.md) and found them correct. The repairs are included. No human has read them. This addresses the question about neighbouring widths in [issue 12](https://github.com/JonasMoss/phorogram/issues/12). The results below concern rates for samples. They do not give sharp risk constants. For those see [Least width and price per bin](../entries/width-and-price.md).

For a prescribed split fraction [priced-trees.tex](../note/priced-trees.tex) has the leading term of the risk for actual samples, under stronger assumptions on the least width.

## A sufficient condition and a counterexample

Take iid observations of density $f\in H^1[0,1]$, $f\le M$, and write $T=n^{1/3}$. For an ordered partition $P$ write $h_i$ for its widths, $D$ for its number of bins and
$$
V(P)=\sum_{i<D}|\log(h_{i+1}/h_i)|.
$$
Use empirical heights $H_P$ and half-open intervals, including 1 at the right end. Let the allowed family be arbitrary, possibly chosen on the same sample. Assume the following for every realization.

1. All widths are at least $w_n\ge a\log(n)/n$ for a fixed $a>0$.
2. $V(P)\le bD$ throughout the family, for a fixed $b$.
3. Some allowed partition has at most $BT$ bins and maximum width at most $B/T$, for fixed $B$.

**Proposition 1.** For every sufficiently large fixed $\lambda$ depending only on $a,b,M$, minimizing
$$
-n\|H_P\|_2^2+\lambda D
$$
gives $E\|H_{\hat P}-f\|_2^2=O(n^{-2/3})$ and $E\hat D=O(T)$. Measurable choices within 1 of the infimum suffice throughout. Alternatively, drop condition 2 and use $\lambda(D+V)$, with $V=O(T)$ for the comparator in 3.

**A price proportional to height is different.** The proposition charges $\lambda$ for every bin. The entry's least squares price $\lambda\sum_I\widehat f_I(1-N_I/n)$ charges little where $f$ is small. If $f\ge m>0$ and $a$ is large, it lies between fixed multiples of $D-1$ with high probability, and the proof below applies. Without $f\ge m$ the referee gives an argument that it fails for $f(x)=2x$ (**Conjecture** until someone else has checked it).

**In Lean.** [`price_rate`](../lean/AllowedBins/Main.lean) has one general cost $c(P)$ with $D+V\le\beta c$ on the family and $c\le bT$ for the comparator. Taking $c=D$ or $c=D+V$ gives the two versions above. It assumes that the loss and the number of bins of the selected partition are measurable.
[`uniform_bound`](../lean/AllowedBins/Main.lean) needs no measurability: one integrable random variable of mean $O(T)$ bounds $n\|H_P-f\|^2+D$ for all such families, costs and near minimizers at once. The Lean proof counts partitions by repeated halving instead of by code, and compares the selected partition with a refinement of itself.

**Likelihood version.** If also $f\ge m>0$, the same conclusions hold for minimizing $-2nP_n\log H_P$ plus the indicated penalty, with a sufficiently large fixed multiplier depending also on $m$. Every $a>0$ is allowed (Lean). The proof on paper below needs $a$ large, depending on $m,M$. Loss is still integrated squared error. We make no claim about expected forward KL with empty bins.

**Proposition 2.** For least squares the lower width condition matters. For $1/n\le w_n=o(\log(n)/n)$, even the class of dyadic prunings with adjacent ratios in $[1/2,2]$ and widths at least $w_n$ fails for every fixed price. For $f(x)=1/2+x$, with probability tending to one the selected loss is at least $c n^{-1/4}\log n$. The same lower bound works for any larger family with a nonnegative penalty bounded by a fixed multiple of $D$ on these prunings. This includes $\lambda(D+V)$ and unrestricted families with a fixed neighbouring ratio bound of at least two. The exponent in this example is only a convenient witness.

**What Lean proves** ([`sparse_fails`](../lean/AllowedBins/SparseMain.lean), [`sparse_mean`](../lean/AllowedBins/SparseMain.lean)). Let $f\in H^1$ be bounded away from zero and let $w_n=o(\log n/n)$, with no lower limit on $w_n$. Every bin is offered at least one cut, and offered cuts leave the share $\eta$ on both sides. Then the best tree, and the best pruning of every fully grown tree, have loss at least $n^{-\delta}$ for every $\delta>0$ and all large $n$, with probability at least $1-1/n$ and in the mean. The price is $\lambda D$ or $\lambda\sum_I\widehat f_I(1-N_I/n)$.
The step for one sample ([`sparse_event`](../lean/AllowedBins/Sparse.lean)) holds for every larger family of partitions too, if the penalty is nonnegative and at most a multiple of $\sum_I(1+\widehat f_I)$ on the prunings of one such tree.

The proof is simpler than the one below in two places.

* *Data-dependent trees.* A dense cell of width $w$ meets at most two bins of width at least $w$, so one of them holds half of its points. Hence every fully grown tree has a hot leaf in each block, whichever cuts were chosen. Keep the paths to these leaves and stop elsewhere at width $n^{-1/5}$. Each path has $O(\log n)$ cuts.
* *No cross term.* Let $Q$ be the coarse pruning at width $n^{-1/5}$. The chosen fit has $\int H^2\ge\int H_Q^2+\varepsilon$ with $\varepsilon=\frac12n^{-\delta}$, while $H_Q$ is close to $f$. The two histograms can differ this much in $\int H^2$ only if the loss is of order $\varepsilon^2$ or more. With $n^{1-\delta}$ blocks this works for every small $\delta$.

## Examples

* Bounded neighbouring ratios give condition 2 immediately. Equal bins give 3 when the floor permits them.
* In any binary tree with child fractions at least $\eta>0$, the change in log width across consecutive leaves is bounded by $\log(1/\eta)$ times their tree distance. Walking the leaves in order traverses each edge at most twice, so $V\le4(D-1)\log(1/\eta)$ (Lean, [`variation_le`](../lean/AllowedBins/Trees.lean)). This allows **all** balanced cut locations, including data-dependent ones. The neighbouring ratios themselves may be unbounded.
* A prescribed Kakutani hierarchy, a finite split menu, and a CART tree grown with a fixed balance restriction all qualify if they can be pruned at the first width $\le 1/T$ along each path. Such widths are at least $\eta/T$, so $D\le T/\eta$. Early stopping before this scale requires a separate approximation argument. Ordinary CART with cuts arbitrarily close to an endpoint has no such balance guarantee.
* With only a floor, $V\le2\sum_i\log(h_i/w_n)\le2D\log(1/(Dw_n))$. Thus the worst-case geometry charge has the familiar order of the logarithmic model selection penalty. A single tiny interior bin between two large ones pays for two large changes. A chain of gradual changes pays through its bin count. This bound does not determine an optimal multiplier.

## Proof of Proposition 1

Write $\nu=\sum_{j=1}^n\delta_{X_j}-nf\,dx$ and
$$
Z(I)=|I|^{-1/2}\sup_{J\subseteq I}|\nu(J)|
$$
where $J$ ranges over subintervals. We first prove, with probability at least $1-O(n^{-5})$, simultaneously for **all** partitions of minimum width $\ge a\log(n)/n$,
$$
\frac1n\sum_{I\in P}Z(I)^2\le C_{a,M}(D+V+\log n). \tag{1}
$$

**Counting covers.** Put $s_i=2^{-k_i}\le h_i<2s_i$ using the largest such dyadic length. Round internal endpoint $i$ down to a multiple of $r_i=\min(s_i,s_{i+1})/8$, calling the result $y_i$. Keep 0 and 1 fixed and put $r_D=0$. The deterministic boxes $B_i=[y_{i-1},y_i+r_i]\cap[0,1]$ of this code contain the bins, have length at most $3s_i$, and are disjoint within each parity. Indeed each extension beyond a bin is at most one eighth of the width of the intervening neighbour. Retain only codes realized by some partition.

There are $O(\log n)$ choices of $k_1$. Given the scales and $y_{i-1}$ there are at most $C 2^{(k_{i+1}-k_i)_+}$ choices of $y_i$ for $i<D$. Put $A=\sum |k_{i+1}-k_i|\le D+V/\log 2$. The integer differences of total absolute size $A$ have at most $2^D 2^{A+D}$ choices by signs and compositions. Thus the number at fixed $D,A$ is at most $C\log(n)\exp(C(D+A))$.

**Noise on the boxes.** First replace the sample by a Poisson process of intensity $nf$, keeping the same centering. For any fixed box of length $u$, the compensated counting process from its left end has maximal absolute deviation tail at level $t$ bounded by $2\exp[-t^2/(2(nMu+t/3))]$ by the exponential martingale inequality. An interval increment is bounded by twice that maximum. With $Y_B=Z(B)^2/n$ this gives
$$
\Pr(Y_B>x)\le 2\exp[-c_M\min(x,\sqrt{nux})].
$$
Here and below $Z$ uses the **unnormalized** measure $\nu$.

There are polynomially many individual boxes, since all endpoints lie on a common grid of step at least $a\log(n)/(16n)$. For $u\ge a\log(n)/n$ choose a fixed $K=K(a,M)$ so large that all $Y_B\le K\log n$ except with probability $O(n^{-8})$. The truncated variables $Y_B\wedge K\log n$ have uniformly bounded exponential moments at a fixed positive argument by the same tail bound. Within each parity they are independent for a fixed code. Exponential Markov on each parity, followed by the code count and a geometric sum over $D,A$, bounds their sum by $C(D+A+\log n)$ simultaneously except with probability $O(n^{-8})$. Since $Z(I_i)^2\le3 Z(B_i)^2$, conditioning on exactly $n$ points at a cost $O(\sqrt n)$ proves (1) as stated.

**Controlling the contrast.** Subdivide each bin into $\lceil Th_i\rceil$ equal pieces. The new partition has at most $D+T$ pieces of length at most $1/T$, and minimum width at least $a\log(n)/n$ eventually. Its log variation is at most $V+2D\log2$, since new widths lie between half and all of $\min(h_i,1/T)$. For any function $g$ absolutely continuous inside each original bin, integration by parts on a new piece $I$ gives
$$
|\nu(g1_I)|\le Z(I)(\|g\|_{L^2(I)}+2|I|\|g'\|_{L^2(I)}).
$$
Indeed the endpoint value differs from the average by at most the integral of $|g'|$. Cauchy–Schwarz, (1) and Young's inequality now give, for every fixed $\epsilon>0$,
$$
|\nu g|\le\epsilon n\|g\|_2^2+C_\epsilon(D+V+T+T\|g'\|_2^2), \tag{2}
$$
where the derivative is taken inside bins.

For $g=H_P-f$, the least squares score plus a common random constant is $n\|g\|^2-2\nu g$. The derivative term is fixed. For the comparator, the squared projection bias is at most $(B/T)^2\|f'\|^2$, and $n$ times the noise loss is bounded by (1). Thus its penalized score after centering is $O(T)$. Apply (2) to the selected fit, choose $\epsilon<1/4$ and absorb the complexity term using the penalty. This gives $n\|g\|^2+D=O(T)$ on the event. On its complement $\|H_P\|^2\le 1/w_n$ and $D\le1/w_n$, sufficient for expectations.

For likelihood, take $a$ large. Uniformly over allowed intervals, empirical heights are in $[m/2,2M]$ except with probability $O(n^{-5})$. This follows by enclosing and inscribing intervals on the grid of step $n^{-2}$ and applying multiplicative Chernoff bounds with relative tolerance $1/4$ to all grid intervals of length at least $a\log(n)/(2n)$. On this event the centered score is $2n\,\mathrm{KL}(f,H_P)-2\nu\log(H_P/f)$. Taylor's theorem and unit integrals make the KL term comparable to squared loss, while $g=\log(H_P/f)$ satisfies $\|g\|\le C\|H_P-f\|$ and $\|g'\|\le\|f'\|/m$. The same argument applies.

## Brownian version without a floor

In the local model $dS=x\,dx+dW$ on $[0,L]$, $L\ge1$, put $H_I=S(I)/|I|$. Allow arbitrarily short bins. Assume the family includes some partition with $D+V\le BL$ and maximum width at most $B$. Minimize $-\sum_I |I|H_I^2+\lambda(D+V)$ within 1. For sufficiently large fixed $\lambda$, expected true cost and expected bin count are both $O_B(L)$ (constants may depend on $\lambda$). Again one can use $\lambda D$ alone under $V\le bD$, choosing the multiplier accordingly.

To see this, measure scales relative to $L$, using $s_i=L2^{-k_i}$. At least one width is $\ge L/D$, so $k_1\le\log_2 D+1+A$. This replaces the finite range for the first scale in the code count. Use $Z(I)=\sup_{J\subseteq I}|W(J)|/\sqrt{|I|}$. Reflection gives a uniform exponential moment for $Z(B)^2$ at every scale with a sufficiently small positive exponent. The same two parity sums yield, simultaneously for all finite partitions,
$$
\sum Z(I)^2\le C(D+V+U)
$$
with $\Pr(U>t)\le C e^{-t}$ for $t\ge0$. There is no truncation or conditioning.

Subdivide at unit scale as above. For $g=H_P-x$, integration by parts defines $\int g\,dW$ pathwise on each bin, even after selection. The same inequality gives
$$
\left|\int g\,dW\right|\le\epsilon\|g\|^2+C_\epsilon(D+V+L+U),
$$
since the squared derivative integrates to $L$. Centering the score adds $\int x^2dx+2\int x\,dW$, giving true cost minus twice this noise integral plus penalty. The comparator has true cost at most $B^2L/12+C(BL+U)$. Absorption gives the claim. Thus the local model has no sparse-count obstruction. This result bounds risk uniformly in the floor and does not assert convergence to a single constant.

## Proof of Proposition 2

Let $h$ be the smallest dyadic width $\ge w_n$ and $u=nh$, so $1\le u=o(\log n)$. Start with $K=2^{\lfloor(3/4)\log_2 n\rfloor}$ equal blocks. With probability tending to one every block contains a dyadic cell of width $h$ with count at least
$$
k=\lceil A\sqrt{u\log n}\rceil
$$
for any fixed large $A$. Indeed in the Poisson model each mean is in $[u/2,3u/2]$. The probability of exactly $k$ is at least $\exp(-3u/2)(u/(2k))^k=n^{-o(1)}$, since $\sqrt{u/\log n}\log(\log n/u)\to0$. There are $n^{1/4-o(1)}$ independent trials per block. A union bound and conditioning give the claim.

Mark one such cell per block. Starting at the block level and working down, split every current interval of width $s>h$ whose distance to the marked union is at most $s$. This creates all marked cells, with $D\le C K\log n$ since each mark causes only a bounded number of splits per level. Adjacent leaves have ratio at most two. Otherwise a leaf of width $s$ borders a leaf of width at most $s/4$, whose ancestor of width $s/2$ touching the boundary was split. The larger leaf was therefore within $s$ of a mark and had to split too.

For any partition, write $f_P$ for its bin averages, $N_P=n\|H_P-f_P\|^2$ and $B_P=n\|f_P-f\|^2$. The centered empirical score is exactly
$$
B_P-N_P-2\nu(f_P-f)+\mathrm{pen}(P).
$$
Uniformly over partitions, $|\nu(f_P-f)|=O_P(\sqrt n)$ by the empirical CDF inequality and bounded variation, since $f_P$ is increasing with range at most one. For the constructed partition $B_P\le n/(12K^2)$ and $N_P\ge K(k-3u/2)^2/u\ge A^2 K\log(n)/4$ eventually. Choose $A$ large enough to dominate the penalty. The selected score is then at most $-cK\log n$ with high probability. Nonnegativity of bias and penalty forces $N_{\hat P}\ge c'K\log n$, proving the claim.

**A price proportional to height.** The same bound holds for the price $\lambda\sum_I\widehat f_I(1-N_I/n)$. On the constructed partition, with $\bar f_I$ the average of $f$ over $I$,
$$
\sum_I\widehat f_I\le\tfrac32D+\Bigl(D\sum_I(\widehat f_I-\bar f_I)^2\Bigr)^{1/2}\le\tfrac32D+(DN_P)^{1/2},
$$
since every $n|I|\ge u\ge1$. With $D\le CK\log n$ and $N_P\ge A^2K\log(n)/4$ the last term is at most $2\sqrt C\,N_P/A$. Choose $A$ large.

## Limits of the argument

A fixed neighbouring ratio and a fixed minimum child fraction are different conditions. Both imply the log variation bound. The latter alone permits neighbouring widths far apart. No necessity result for $V$ is asserted. A single prescribed partition can have large $V$ and no search cost. The sparse counterexample uses quadratic fitting and says nothing about the sparse likelihood penalty of Rozenholc, Mildenberger and Gather. Sharp constants, adaptation to spikes, and the performance of unbalanced greedy growth remain separate questions.
