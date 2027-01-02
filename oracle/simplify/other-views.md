# Other views of the subject

*Written by an AI agent. No human has read this. A second AI agent [checked the proofs and the dictionary](../reviews/views-referee.md) and made some repairs. Wavelets and minimax theory are in another note. Nothing here is claimed to be new: there was no literature check beyond the sources at the end.*

## The answer

**Keep the present opening.** No other field covers as much as *who picks the bins, and from which list*. One view deserves a page, and one a paragraph:

1. **Information theory gets a page**, after Theorem 3.5. A partition is a message about the noise.
2. **The derivative in the noise level gets a paragraph**, in section 6. One line of calculus explains the factors two and four.

Testing the views gave three results (**Paper**, below):

* Lists do as well as descriptions at every budget. This answers the first open question of the [entry on freedom](../entries/freedom.md#open).
* The factor four is not about cuts. With white noise it follows from the power of the noise level alone.
* $n^{2/3}\,\mathbb EL_*=CJ+O(n^{-1/6}\sqrt{\log n})$ for smooth, strictly monotone densities. This is a partial answer to open problem 8.

## The ranking

| | View | What it explains | Where it stops | Use |
|:-:|:--|:--|:--|:--|
| 1 | Coding | 3.5, runs, fractions, the first order of the critical price | Pilots, $0.664$, sections 6 to 8 | A page |
| 2 | Optimism | 6.3, the string's gap, a check on 5.2 | Anything without a fit | A paragraph |
| 3 | Segmentation energy | 3.1, the shares $\frac13$ and $\frac23$ | No value for $C$ | Sums over bins, as in our local model. Gives a rate |
| 4 | Quantization | 2.1, 2.2 | All hindsight | Two sentences |
| 5 | Monotone fits | 5.5 | The other rules | Already in section 5 |
| 6 | Crossings and branching | 7.1, 9.4 | The loss | Already in section 7 |
| 7 | Bayes | Prices, as priors | Constants | A remark |

## 1. Coding

**The dictionary.** The source is the noise in the counts. A codeword is a partition, and a list of $e^b$ partitions is a codebook. The distortion is the loss, a sum over stretches of the axis. The block length is the number of natural lengths, of order $n^{1/3}$, and the rate is in nats per natural length.

So yes, the best loss as a function of nats per natural length is a rate-distortion curve. Let $c(W,P)=\sum_I\bigl(\frac{|I|^3}{12}+\frac{(\Delta_IW)^2}{|I|}\bigr)$ be the cost in the [local model](../entries/oracle-loss.md#why) on $[0,T]$. The least cost is additive up to a bounded mean cost at block ends, and the blocks are independent. Shannon's theorem is about this setting.

**An exact formula, but not a number.** Stay in the local model and charge $s$ per nat. Since $I(W;P)$ is the least mean relative entropy to a fixed law $q$ of partitions, the least cost per unit of length is
$$
\Pi(s)=\lim_{T\to\infty}\frac1T\inf_q\ \mathbb E\Bigl[-s\log\int e^{-c(W,P)/s}\,q(dP)\Bigr].
$$
This is the classical Lagrangian form. It is also a free energy at temperature $s$, and the best choice is a Gibbs law over partitions. Temperature zero is the oracle with $C$. Infinite temperature is the best fixed partition with $C_{\rm fix}$. How $D(\nu)$ for a density $f$ follows from $\Pi$ is not worked out here. We cannot evaluate the infimum, and random coding gave nothing beyond the two [known ends](../entries/freedom.md#1-nats).

**What it explains.** The threshold in Theorem 3.5 is the statement that the block length is $n^{1/3}$. The first nats gain a square root, as the best of $e^b$ nearly normal variables does. Runs, and trees with $q$ fractions, are codes that cost about a logarithm of nats per run or cut.

**To first order the critical price is a code length.** To name $k$ edges on a grid of $1/w$ places takes $\log\binom{1/w}k\approx k\log\frac e{kw}$ nats. On the scale of $2\log$ likelihood, with $k=c\,(n/\Lambda)^{1/3}$, that is per bin
$$
2\log\frac{e}{kw}=\Lambda+\tfrac23\log\Lambda+O(1),\qquad\Lambda=2\log(n^{-1/3}/w).
$$
So the edges alone cost the critical price $\Lambda$ to first order. The second term does not fit. The jump is at $\Lambda+\frac53\log\Lambda$ ([section 3 there](../entries/width-and-price.md#3-inside-the-window)), and the code gives $\frac23\log\Lambda$. That is the term in the penalty of Rozenholc, Mildenberger and Gather ([section 6 there](../entries/width-and-price.md#6-usual-penalties)), which counts the same partitions. So a code for the edges alone ends on the bad side of the jump.

**Minimum description length.** A two-part code also charges each height about $\frac12\log\frac nk$ nats, so about $\frac23\log n$ per bin on the same scale. With $w=(\log n)^4/n$ the price is then $q=\frac32$ of $\Lambda$, and Theorem 5.2 gives the limit $1.31$ in the units of its table. This is formal, because the penalty is not linear in $k$.

**What it cannot explain.** A pilot finds the good partition without being told the noise, and no count of nats says so. The taut string searches everything and keeps $0.664$.

## 2. Optimism

Let $Y=\mu+\sigma\xi$ with white noise $\xi$. A rule picks $\hat g$ to minimize the score $\|g\|^2-2\langle g,Y\rangle$ over a set $K$. Any set will do: histograms with $k$ bins of a least width, monotone functions, a ball. The loss is $R=\mathbb E\|\hat g-\mu\|^2$, and the gap between loss and score is $\Delta=2\sigma\,\mathbb E\langle\hat g,\xi\rangle$, the covariance penalty. Let $V(\sigma)$ be the mean least score plus $\|\mu\|^2$. Then $R=V+\Delta$.

**Proposition 1** (**Paper**). *Assume that minimizers exist and the means are finite. Let $v_0=\inf_K\|g-\mu\|^2$, and let $v_0-V(\sigma)\sim c\,\sigma^a$ as $\sigma\downarrow0$, with $c>0$, $a>1$. Then*
$$
\frac{\Delta}{R-v_0}\to\frac a{a-1}.
$$

*Proof.* On each sample the least score is an infimum of functions affine in $\sigma$, so $V$ is concave. Its slope is $-2\,\mathbb E\langle\hat g,\xi\rangle$, so $\Delta=-\sigma V'$. For a concave function a power law can be differentiated, so $\Delta\sim ac\sigma^a$. Hence $R-v_0=V-v_0+\Delta\sim(a-1)c\sigma^a$. $\square$

With $\sigma^2=1/n$ the excess loss has the rate $n^{-a/2}$.

The proposition needs the power law with its constant, not only the order of the loss.

* Fixed cuts: rate $n^{-1}$, $a=2$, factor two. This is AIC.
* A fixed number of fitted cuts on a slope: rate $n^{-2/3}$, $a=\frac43$, factor four. This is Theorem 6.3.
* Monotone fits on a slope, and so the string between its turns: the same rate, the same factor four.

So **four belongs to the rate $n^{-2/3}$, not to cuts.** This explains why the factor is the same for every $f$ and $k$. The [entry](../entries/bin-number.md#1-how-large-is-the-gap) has the scaling argument for Brownian motion minus a parabola. The Lean proof for samples is still needed, since there $\sigma$ cannot be varied. A [simulation](gap-check.py) with $\mu(x)=x$ gives $2.96$, $3.35$, $3.56$ for the monotone fit and $3.03$, $3.38$, $3.75$ for two bins, at $\sigma=0.03$, $0.01$, $0.003$.

*Earlier work.* For one cut the identity is due to Groeneboom (2011) and Janson (2013). Pimentel ([2014](https://arxiv.org/abs/1207.4469)), Theorem 3, proves it by a derivative like ours. Watanabe ([2010](https://arxiv.org/abs/1001.2957)), (38) and (39), has a smooth model of rate $n^{-2/3}$ in which the gap is four times the excess, without any cut. He does not remark on the ratio. We have not found the general formula ([check](../reviews/novelty-views.md#2-the-factor-four)).

**With a price.** Add $\lambda\sigma^2$ per bin, and let $P$ be the mean total price. Let $v_0=0$, and let $V\sim-c(\lambda)\,\sigma^{4/3}$ for all $\lambda$ in an open interval. Now $\sigma V'=2P-\Delta$ and $V=R-\Delta+P$, so $\sigma V'\sim\frac43V$ gives
$$
\Delta=4R-2P\quad\text{to first order.}\tag{1}
$$
The law for $V$ can be differentiated because the least score is concave in the pair $(\sigma,\lambda\sigma^2)$. For Theorem 5.2 this is a sketch, since $\Lambda$ also changes with $\sigma$, but only slowly. It fits. Take an ordinary bin of $h$ natural lengths and the unit $\Lambda$.

| Price | $h^3$ | $R$ | $P$ | $4R-2P$ | Noise fitted |
|:--|:-:|:-:|:-:|:-:|:-:|
| $q>1$ | $6q$ | $\frac q2$ | $q$ | $0$ | none |
| $\frac12<q<1$ | $6(2q-1)$ | $q+\frac12$ | $2q$ | $2$ | one noise bin, gain $1$ |

The gap is twice the noise fitted, up to a term that is small here. So the last column must be half of the one before, and it is.

**What it cannot explain.** It gives no constant, and says nothing about an oracle or a pilot.

## 3. Segmentation energy

The local model is a sum over the intervals of a partition of a line, like the energy of Potts and of Mumford and Shah, without a price per jump. But it is not their energy for noisy data. There the fit is compared with the data, so noise that a bin picks up lowers the energy. Here the fit is compared with the true slope, and the same noise counts as loss. $C$ is the ground state energy per unit length. Cutting at a point costs a bounded amount, so the limit exists, and the error at length $T$ is $O(1)$ ([proof](../notes/brownian-constant.md#1-existence-bounded-boundary-error-and-a-scaling-identity)). Multiplying the bias by $b$ multiplies the energy by $b^{1/3}$, which gives the shares $\frac13$ and $\frac23$. All this is in our proofs. What they do not use is that the $O(1)$ gives a rate for samples (Proposition 3).

## 4. Quantization

Bins of density $\lambda(x)$ have the bias $\frac1{12}\int f'^2/\lambda^2$. This is Bennett's integral with $f'^2$ in place of the source density. The best $\lambda$ for a given number of bins is proportional to $(f'^2)^{1/3}$, with the value $\frac1{12}\bigl(\int|f'|^{2/3}\bigr)^3$: the formula of Panter and Dite. So the value in Theorem 2.2 is their formula. Theorem 2.2 has it for every $f\in H^1[0,1]$ and adds that the sample does not matter. Theorem 2.1 is the same integral plus a price $\frac1n\int f\lambda$. The price has the weight $f$, which their problem lacks, and that is where $J$ comes from. Once bins are chosen after the data, the cells depend on the noise and the view ends.

## Two more payoffs

### Lists do as well as descriptions

$D(\nu)$ and $D_{\rm list}(\nu)$ are defined in the [entry](../entries/freedom.md#1-nats).

**Proposition 2** (**Paper**). *For every density $f\in H^1[0,1]$ and every $\nu\ge0$, $D(\nu)=D_{\rm list}(\nu)$.*

*Proof.* $D\le D_{\rm list}$ is clear. For the converse take a description $Y$ with at most $(\nu+\varepsilon)n^{1/3}$ nats and $n^{2/3}\,\mathbb EL\le y+\varepsilon$. Write $G=F_n-F$. The loss is $\sum_I\int_I(f-\bar f_I)^2+\sum_I(\Delta_IG)^2/|I|$.

1. *Finite alphabet.* Cut $[0,1]$ into $M=n^{1/3}/T$ equal blocks. In each block start at its left end, and keep an edge of the partition only if it is at least $s=\eta n^{-1/3}$ from the last edge kept and from the right end.
   * The block ends are edges now. A new bin consists of one old bin and of pieces of total length at most $2s$. By Cauchy and Schwarz, merging whole bins does not raise the noise. Only the first and the last new bin of a block can contain a part of an old bin that was cut. Compare $f$ on the new bin with its mean on the one old bin: the bias rises by at most $2s|B|\int_Bf'^2$ in a block $B$, in all $2\eta T\int f'^2$ after scaling.
   * The first and last new bin of a block have length at least $s$. Their noise is at most the largest $(\Delta G)^2/|I|$ over intervals of length at least $s$ at that end. By Doob's inequality on dyadic ranges of lengths, and since $f$ is bounded, this is $O(\log(T/\eta)/n)$ in mean per block, in all $O(\log(T/\eta)/T)$ after scaling.
   * Then round the edges to a mesh $\delta n^{-1/3}$. For fixed $T$ and $\eta$ the relative and absolute errors vanish as $\delta\to0$, uniformly over partitions, by the fourth moment of the oscillation of $G$.

   With $\eta=T^{-3}$ and $T$ large all errors are small. They hold for all partitions at once. Zeros and flat parts of $f$ play no role, since only upper bounds on $f$ and $\int f'^2$ are used. The new partition is a function of the old one, so it carries no more nats. In each block it takes one of $A=A(T,\delta)$ values.
2. *Independent blocks.* Couple the sample to a Poisson sample by adding or removing about $\sqrt n$ random points. On the mesh this changes the scaled loss by $o(1)$. The Poisson sample is made from the sample and from random numbers that the description does not use. So given the sample it is independent of the description, and the information does not grow. The blocks $X_j$ of the Poisson sample are independent, so $\sum_jI(X_j;P_j)\le I(X;Y)$.
3. *From a message to a list.* By Theorem 1 of Li and El Gamal ([2018](https://arxiv.org/abs/1701.02827)) there are $Z_j$, independent of each other and of all $X_j$, and $P_j'=g_j(X_j,Z_j)$, such that $(X_j,P_j')$ has the law of $(X_j,P_j)$. Given $Z_j$ the entropy of $P_j'$ is at most $I+\log(I+1)+O(1)$ with $I=I(X_j;P_j)$. The mean loss is a sum over blocks, so it stays the same.
   * Given $Z_j$, write $P_j'$ in a prefix code that is at most $O(1)$ longer in mean and has at most $\log_2A+O(1)$ bits. The mean of $I(X_j;P_j)$ over the blocks is $O(T)$. So over all blocks the code is at most $O(n^{1/3}\log T/T)$ longer in mean than $\sum_jI(X_j;P_j)$.
   * The lengths are independent and bounded, so by Chebyshev the total length is rarely above its mean by more than $\varepsilon n^{1/3}$. Then use a fixed partition with about $n^{1/3}$ equal bins. Its loss has second moment $O(n^{-4/3})$, so these samples do not matter.
   * Fix the best value of $Z=(Z_j)$. Each word now names one partition, and by Kraft's inequality there are at most $2^B$ words of at most $B$ bits. These are the list.
4. Couple back to the sample, and let the errors tend to zero. At $\nu=0$ nothing changes, since the definitions allow $\varepsilon n^{1/3}$ nats. $\square$

*Earlier work.* For stationary sources with a subadditive distortion the statement is Theorem 12.4 of Gray's book ([2011](https://doi.org/10.1007/978-1-4419-7970-4), p. 319), after Mackenthun and Pursley. For independent blocks it is Shannon's theorem, and step 3 is the remark of Li and El Gamal on p. 6. What we add is the cut into blocks. An older version of step 3 used random coding, as in Kostina and Verdú ([2012](https://arxiv.org/abs/1102.3944)), Theorem 1. See the [literature check](../reviews/novelty-views.md#1-lists-and-descriptions).

### A rate in Theorem 3.1

**Proposition 3** (**Paper**). *Let $f\ge a>0$ be a density on $[0,1]$ with a Lipschitz derivative and $|f'|\ge a$. Then*
$$
n^{2/3}\,\mathbb EL_*=CJ+O\bigl(n^{-1/6}\sqrt{\log n}\bigr).
$$

It applies to $\frac12+x$.

*Proof.* All errors are relative to $n^{-2/3}$. We change a partition that is nearly best for the sample into one for the local model, and back. Steps 1 to 3 apply in both directions.

1. *No short bins.* Merge as above, now with $[0,1]$ as the only block, so that all bins are at least $s=\eta n^{-1/3}$ long. No bin is cut, so the noise does not rise. The bias rises by $O(s\sum|I|^2)+O(s^2)$. Since the bias of a bin is at least $a^2|I|^3/12$, we have $\sum|I|^2\le(\sum|I|^3)^{1/2}=O(\sqrt L)$. The error is $O(\eta)$.
2. *Brownian motion.* Replace $G$ by $n^{-1/2}(W(F)-F\,W(1))$ with an error $O(\log n/n)$ (Komlós, Major and Tusnády). The root of the noise is a norm. It changes by at most $O(\log n/(ns))$ from this error, and by $O(n^{-1/2})$ if the term $F\,W(1)$ is dropped. The root of the loss is of order $n^{-1/3}$, so the errors are $O(\log n\,n^{-1/3}/\eta)$ and $O(n^{-1/6})$.
3. *Blocks.* Cut into blocks of length $bn^{-1/3}$. In the coordinate $u=F(x)$ each block is the local model with constant coefficients, up to a factor $1+O(bn^{-1/3})$ that holds for all partitions at once. Cutting at all block ends, or freeing the end bins, changes the mean least cost by $O(1)$ per block. This is the bounded error of section 3. The errors are $O(bn^{-1/3})$ and $O(1/b)$.
4. Take $b=n^{1/6}$ and $\eta=n^{-1/6}\sqrt{\log n}$. $\square$

The constant is not explicit, and the exponent is probably not the best. Only short bins stand in the way: the errors from $F\,W(1)$ and from the blocks can be lowered to $O(n^{-1/3}\sqrt{\log n})$ (**Paper**, [proof](../reviews/views-referee.md#what-limits-the-exponent), not checked by another agent). What is missing is a bound on how many short bins a nearly best partition needs. So this does not yet say how large $n$ must be.

## Tempting, but empty

* **Max-plus products.** The dynamic program is a product of random matrices in the algebra of minimum and plus, and $C$ is its growth rate by definition. We found no value, variance or rate in this that the blocks do not give.
* **Averaging over partitions.** The Gibbs law in section 1 picks one partition. An average of histograms has more pieces and other heights, so $C$ is no longer the yardstick.
* **Priors on partitions.** Given $k$, a uniform prior on edges is the code above. Nothing is gained for constants.
* **Counting bins by Stein's identity.** It gives the string [two bins per unit of loss](../notes/string-budget.md#2-the-number-of-bins-of-the-string), because the fit is a projection on a convex set. Free partitions are not convex.

## How the survey would open

> *A histogram is a code.* The noise in a sample is a long message, one symbol for each natural length. A partition describes it. Say nothing about the noise, and the best loss is $0.83\,n^{-2/3}J$. Describe it fully, and it is $0.22$. In between there is one curve, in nats per natural length. A rule that fits the sample must pay for the nats its edges take.

**Compared with the present opening.** This one has one axis instead of two, and Theorem 3.5 becomes the centre. But its curve is known at the two ends only, and it has no place for the pilot, the taut string and equal bins with AIC, which are what a user wants to know. The present opening starts with a question that everybody has, and every theorem fits in it. So it is better. The quotation suits the page after Theorem 3.5.

## Sources

* Read: Dembo and Kontoyiannis ([arXiv:math/0103007](https://arxiv.org/abs/math/0103007)), Theorems 1 and 10 and Remark 1: random codebooks, and the rate as an infimum over $q$. They assume a finite alphabet and identical blocks, so Proposition 2 has its own proof. Boysen et al. ([2009](https://doi.org/10.1214/07-AOS558)), Theorem 2 and Example 1: the Potts fit as an estimator, with its rate and a logarithm.
* Not opened here: Gray and Neuhoff, *Quantization* ([1998](https://doi.org/10.1109/18.720541)), for Bennett and for Panter and Dite. Efron ([2004](https://doi.org/10.1198/016214504000000692)) for covariance penalties. Komlós, Major and Tusnády (1975) for the coupling. The formulas in section 4 are stated as commonly known.
* The identity behind the factor four is [in print for one cut](../../literature/bins-and-penalties.md). Meyer and Woodroofe use the same derivative for [monotone fits](../../literature/taut-string.md).
