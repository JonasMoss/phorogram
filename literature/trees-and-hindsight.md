# Trees, forests and hindsight: what was known

*Literature check for thread F9 and [issue 3](https://github.com/JonasMoss/phorogram/issues/3), by an AI agent, 31 December 2026. No human has read this.
Page numbers count the pages of the arXiv PDF. "Not found" means a limited search, not that a result is new.*

## The answer

* **End cuts and the iterated logarithm are known. Our statement about every pruning was not found.** Two papers from 2026 come close and must be cited:
  Xu, Cai and Tan (August) and Fedchenko (December).
* **Greedy splitting at rate $n^{-2/3}$ up to logarithms is known** in one dimension, for regression.
* **The hindsight constants were not found.** Oracles in the literature mostly fix the partition before the noise, or give rates without constants.
* **Limits on hindsight.** That little information buys little is known, and so is the split between cuts that oscillate and cuts that do not, without noise. The thresholds and curves were not found. See [below](#freedom-nats-runs-and-fixed-fractions).
* **Nothing opened contradicts us.** One claim needs a clearer scope, see [below](#does-anything-contradict-us).

**Sources.** Marks in the table: **O** opened (the cited statement was read in the full text), **A** abstract only, **S** seen only through another paper or a search summary.
Full texts came from arXiv, and for Aistleitner and Hofer, Bühlmann and Yu, Donoho, Donoho and Johnstone, Gey and Nédélec, Ishwaran, Kakutani, Kanazawa, Nobel (1996) and Scott from the owner's library. Pages of these are the printed ones, except for Ishwaran. Earlier checks, not repeated here: [trees](../oracle/notes/split-literature-trees.md), [Kakutani](../oracle/notes/split-literature-kakutani.md), [CART and width](../oracle/notes/cart-width-literature.md), [bin counts](irregular-count/README.md).

## Our statements

| Our statement | Closest earlier result | Verdict |
|---|---|---|
| **F4.** Even the best pruning of CART has rate $n^{-2/3}$ only if leaves have width of order $n^{-1/3}$, or order $n^{2/3}$ observations ([draft](../oracle/note/cart-width.pdf)) | **O** Xu, Cai and Tan, [arXiv:2608.15649](https://arxiv.org/abs/2608.15649). Theorem 6.1, p. 17: for $f(x)=\sqrt x$ no single least leaf size is right at both ends. Theorem 7.2, p. 19: end cuts persist when $f$ is not constant but its variation in the cell is below the noise. Remark 7.3 leaves a lower bound for the grown tree open, for risk at a point | **Partly known.** Equivalence for integrated loss over all prunings: not found |
| **F4.** With smaller leaves the loss grows by at least $(\log\log)^{2/3}$, and the best pruning reaches this for all real cuts ([draft](../oracle/note/cart-limits.pdf)) | **O** Cattaneo, Klusowski and Tian, [arXiv:2211.10805](https://arxiv.org/abs/2211.10805). Theorem 4.2, p. 9: a factor $\sqrt{\log\log n}$ in the error of a stump at a point, for constant $f$. **O** Gao, Han and Zhang, [arXiv:1705.06386](https://arxiv.org/abs/1705.06386), p. 2: minimax risk $\sigma^2k\log\log(16n/k)$ for monotone steps with $k\ge2$ pieces | **Partly known.** The source of the factor is known. The power $2/3$ for prunings: not found |
| End-cut preference itself | **S** Morgan and Messenger (1973), and Breiman et al. (1984), Theorem 11.1. **O** Ishwaran (2015), [doi](https://doi.org/10.1007/s10994-014-5451-2), Theorem 4, p. 13 of the file, restates the latter for independent noise. He defends end cuts in deep forest trees, since they keep the sample large (pp. 3 and 5), and says nothing on pruning them away. **O** 2211.10805, Theorem 4.1, p. 8: the first cut has between $n^a$ and $n^b$ observations on one side with probability bounded below. **O** Fedchenko, [arXiv:2612.46357](https://arxiv.org/abs/2612.46357), Corollary 1, p. 12: $P(\hat m\le n^c)\to c$, where $\hat m$ is the smaller side | **Known** |
| **F6.** Greedy splitting with known $f$ and empirical heights has rate $n^{-2/3}$ from one bin ([note](../oracle/notes/greedy-one-bin.md), Theorem 2) | **O** Mazumder and Wang, [arXiv:2310.17114](https://arxiv.org/abs/2310.17114), Theorem 2.3, p. 6, and Example 2.1, p. 7: CART of chosen depth has rate $n^{-2/3}$ up to logarithms for linear $f$ and uniform $X$. **O** 2608.15649, Theorem 3.1, p. 9: stopping when the gain is below $C\log n/n$ gives $(\log n/n)^{1/3}$ at every point where $f$ is Lipschitz, if each cell has a cut that removes a fixed share of its variance. **O** Nobel (1997), [doi](https://doi.org/10.1109/18.605573), author's manuscript, Theorems 2 and 4, pp. 12–13: greedy splitting without noise in the heights is consistent, no rate | **Partly known.** Splits judged with known $f$, no logarithm, no stopping parameter: not found |
| Greedy cuts of $f$ itself solve $f(u)=\frac12(m_1+m_2)$ and share $\int\lvert f'\rvert^{2/3}$ equally (Theorem 1 there) | **O** Banerjee and McKeague (2007), [arXiv:0708.1820](https://arxiv.org/abs/0708.1820), p. 4: the same equation for the best stump. **O** Mirebeau and Cohen, [arXiv:1101.1452](https://arxiv.org/abs/1101.1452), Theorem 4.1, p. 14: greedy bisection of triangles is asymptotically optimal up to a constant, for convex $f$ and linear pieces. The density $\lvert f'\rvert^{2/3}$ of the best knots is classical ([Barrow and Smith](README.md#closest-results)) | **Partly known.** The equation is known. The equal sharing by greedy cuts: not found |
| **Oracle.** The best partition for the sample has loss $C n^{-2/3}\int(f\lvert f'\rvert)^{2/3}$ with $C\approx0.22$, against $0.83$ for bins fixed in advance ([entry](../oracle/entries/oracle-loss.md)) | $0.8255$ is [Kogure's](README.md#closest-results). **O** Donoho and Johnstone (1994), [doi](https://doi.org/10.1093/biomet/81.3.425), p. 428: an oracle that knows $f$ picks the partition. The ideal risk is an infimum of risks, so the partition does not see the noise. **O** Kanazawa (1992), [doi](https://doi.org/10.1214/aos/1176348523), Theorem 1, p. 296: a constant for Hellinger distance, with cuts at order statistics of fixed rank. **O** Boysen et al. (2009), [arXiv:0902.4838](https://arxiv.org/abs/0902.4838), Theorem 2 and Example 2, p. 8: least squares with a price per jump has rate $(\log n/n)^{1/3}$ in $L^2$ for Lipschitz $f$, no constant | $0.83$ **known**. $0.22$ **not found** |
| The Brownian problem behind $C$ | **O** Creutzig, Müller-Gronbach and Ritter (2007), [arXiv:math/0612313](https://arxiv.org/abs/math/0612313), Theorem 2, p. 3: a Brownian path by $k$ polynomial pieces, knots chosen from the path. An exact constant in the sup norm, by iid stopping times. For $L_p$, $p<\infty$, two bounds with different constants. **O** Kon and Plaskota (2005), [doi](https://doi.org/10.1016/j.jco.2004.11.001), Theorem 4, p. 223, and **O** (first two pages only) Creutzig and Lifshits (2008), [doi](https://doi.org/10.1007/978-3-540-74496-2_10), Theorem 1, p. 196: orders only. In all three the path is the target and there is no noise. **O** Lifshits and Podchishchailov, [arXiv:2411.04690](https://arxiv.org/abs/2411.04690), Theorem 1.1, p. 6: explicit law of the slope of a taut string along a Wiener path | **Not found.** Another cost, and no scaling links the two |
| **Attainment.** A rule from the sample matches the oracle with factor one ([entry](../oracle/entries/attainment.md)) | **O** Donoho and Johnstone (1994), Theorem 5 and pp. 442–443: within a factor of order $\log^2n$ of the ideal risk for piecewise polynomials, by wavelets. They know of no such result for direct piecewise fits. **O** Donoho (1997), [doi](https://doi.org/10.1214/aos/1069362377), Theorem 7.2, p. 1885: dyadic CART within a factor of order $\log N$ of its ideal risk. **O** Chatterjee and Goswami, [arXiv:1911.11562](https://arxiv.org/abs/1911.11562), Theorem 2.1, p. 12: factor $(1+\delta)/(1-\delta)$, but with a price of order $\log N$ per piece. **O** Kon and Plaskota (2005), Theorem 1, p. 216, and Corollary 1, p. 218: for random $f$ with a known prior, the best approximation of the posterior centre is within a factor 4 of the best rule from the same data. Factor one is known for [small families](../oracle/notes/split-literature-trees.md#e-the-tree-closest-to-a-pilot-attains-the-oracles-limit) | **Partly known.** For all partitions: not found |
| **F7.** One shift of the dyadic grid, chosen with hindsight, does not beat the bound for halving ([note](../oracle/notes/translated-haar.md)) | **S** Simonoff and Udina (1997), [doi](https://doi.org/10.1016/S0167-9473(96)00040-0): the anchor of equal bins has a lower-order effect on MISE. **O** Arlot and Genuer, [arXiv:1407.3939](https://arxiv.org/abs/1407.3939), p. 11: a random shift of equal bins leaves the leading bias unchanged. **S** Coifman and Donoho (1995), [doi](https://doi.org/10.1007/978-1-4612-2544-7_9): averages over shifts | **Partly known** for shifts not chosen from the noise. With hindsight: not found |
| **Forests.** Averaging blind histograms gives $n^{-4/5}$, the ends need care, and about $m^2$ trees are needed ([note](../forest/notes/forests.md)) | **O** Arlot and Genuer: $n^{-4/5}$ away from the ends, pp. 12–13. Border effects, p. 11. $q\ge k^2$ trees suffice, pp. 14 and 16. **O** Genuer, [arXiv:1006.2980](https://arxiv.org/abs/1006.2980), Theorem 2, p. 10: variance at most $\frac34$ of a tree's. **O** Scott (1985), [doi](https://doi.org/10.1214/aos/1176349654), Theorem 1, p. 1028: integrated risk of averages over equal shifts, for smooth densities on the line | **Known** for regression with equal or uniform random cuts. Bins narrowed at the ends to repair the rate: not found |

O4, O5 and O9 were not searched again. See the [earlier check](../oracle/notes/split-literature-trees.md), sections B and D.

## Does anything contradict us?

No. Three places where a reader could think so:

1. **Xu, Cai and Tan recommend a least gain instead of a least leaf size.** Our F4 says leaves need a least size. Both can hold. Their
   counterexample $\sqrt x$ is not $C^1$ at 0 and is zero there, and they look at single points. F4 is about positive $C^1$ densities and integrated loss. Their upper bound
   $(\log n/n)^{2/3}$ for the squared error lies above our $(\log\log n)^{2/3}n^{-2/3}$. So F4 should not be sold as general advice to
   prefer a least width. It is about reaching the rate without a logarithm.
2. **Mazumder and Wang say their rate "cannot be improved (by more than a log factor)"**, citing a lower bound for partitions chosen without the data. A footnote on p. 7
   admits the gap. Our lower bound allows hindsight, but only for densities.
3. **Cattaneo, Klusowski and Tian** find a mean squared error of $1/n$ up to logarithms for shallow trees (p. 13). That is for constant $f$, which F4 excludes.

## Issue 3, item by item

* **Kakutani from any start.** Volčič, [arXiv:0901.3235](https://arxiv.org/abs/0901.3235), Remark 2.2, p. 4 (**O**): halving the longest interval, started from
  $[0,\frac25],[\frac25,1]$, is *not* uniformly distributed. Aistleitner and Hofer (2013), [doi](https://doi.org/10.1007/s10231-011-0235-9), Theorem 2.1, p. 532 (**O**), solve the general problem.
  If the numbers $\log(1/p_j)$, for splitting ratios $p_j$, have no common step, every start works. If $\Lambda$ is their largest common step, the starting lengths must be $ce^{\Lambda v_i}$ with integers $v_i$.
  For halving $\Lambda=\log2$, so all ratios of the starting lengths must be powers of two. Our direct argument agrees. *Proof (Paper, not refereed).* All cells inside starting interval $i$ have the same
  length $a_i2^{-k_i}$. Uniformity needs the ratios of these lengths to tend to one. They take finitely many values, so they must reach one, and then all cells are halved together. $\square$
  This concerns the spread of the cuts. It says nothing about squared error.
* **Scott (1985).** It averages heights over equally spaced shifts. No cuts are chosen from the data.
* **Blum et al. (2016)**, [doi](https://doi.org/10.1016/j.cor.2015.10.014). Record only. The comparison with pooled cuts is still to do.
* **Breiman (1996).** Record only. **O** [Bühlmann and Yu (2002)](https://doi.org/10.1214/aos/1031689014) explain bagging of stumps by the $n^{-1/3}$ fluctuation of the split point (Theorem 3.1, p. 940). That varies the sample. We vary the start on a fixed sample.
* **Odd parts of the starting counts, or several greedy starts with pooled cuts:** not found on arXiv, OpenAlex or the web.

## What to borrow or cite

* **Cite first:** 2608.15649 and 2211.10805 in every text on CART, and Banerjee and McKeague for the split equation. The latter corrects the limit law in Bühlmann and Yu's Theorem 3.1 (p. 5).
* **The exact law of a noise cut.** Fedchenko's Corollary 1 may shorten the arguments on end cuts in F4. The proposed penalty (Proposition 9, p. 18) is studied for constant $f$ only.
* **A one-line reason for the power $2/3$.** With $k$ pieces at price $\log\log n$ each, $\min_k(k^{-2}+k\log\log n/n)$ has order $(\log\log n/n)^{2/3}$. The price is the one in Gao, Han and Zhang.
* **Reaching the rate by early stopping.** Miftachov and Reiß, [arXiv:2502.04709](https://arxiv.org/abs/2502.04709), Theorem 26 and Corollary 27, p. 30 (**O**), remove a logarithm in one dimension.
  Remark 28 there says that a lower bound for the noise of greedy trees is missing.

Of little use here: Klusowski ([2006.04266](https://arxiv.org/abs/2006.04266)) and Klusowski and Tian ([2104.13881](https://arxiv.org/abs/2104.13881), Theorem 4.3, p. 12), whose bounds
are logarithmic in $n$ in general. Syrgkanis and Zampetakis ([2007.03210](https://arxiv.org/abs/2007.03210)) treat binary features (**A**).
Hang and Wen ([1905.03729](https://arxiv.org/abs/1905.03729), Theorem 7, p. 10) bound density forests with rates that are not sharp.
Gey and Nédélec (2005), [doi](https://doi.org/10.1109/TIT.2004.840903), pp. 661–664 (**O**), bound the risk of pruned CART given the grown tree, and say that approximation results for CART are lacking.
[Nobel (1996)](https://doi.org/10.1214/aos/1032526958) (**O**) proves consistency, without rates, see below.
The abstracts of [Fryzlewicz (2007)](https://doi.org/10.1198/016214507000000860) and Toth and Eltinge (2011) mention no such constant. Davies and Kovac (2001) (**O**) has [rates](taut-string.md#davies-and-kovac-2001-rates-for-the-string), no constant.

## Nobel in detail

Three papers, all opened. They ask when histograms with data-chosen cells work at all. They have no rates and no constants. Those are what we add.

**Greedy splitting cannot get stuck** ([1997](https://doi.org/10.1109/18.605573), Theorem 2). Split $\mathbb R^d$ greedily under a known distribution $P$ and replace $x$ by the mean of its cell. The squared error tends to zero whenever $\int|x|^2dP<\infty$. The proof is short (Lemmas 1 and 3):

* With $j$ cells there are $j$ candidate cuts, and greedy takes the best. So its gain is at least $\frac1j$ times the sum of the gains on offer.
* All gains together are at most $\int|x|^2dP$. Since $1+\frac12+\frac13+\dots$ diverges, the sum on offer must become small at some step.
* If the error is large, some mass is far from its cell mean. Then a cut there gains a fixed amount. So the sum on offer cannot be small while the error is large.

The first two steps hold for any function in place of $x$. The third is where one needs something about it. Our rate in the [entry on greedy splitting](../oracle/entries/greedy.md#1-the-rate-from-one-bin) uses a stronger form: in every bin one cut removes a fixed *share* of the bias.
Used as they stand, Nobel's steps bound only the least sum on offer, by a constant over $\log k$ after $k$ cuts.

**When data-chosen cells are consistent** ([Lugosi and Nobel 1996](https://doi.org/10.1214/aos/1032894460), Theorem 1, for densities in $L^1$; Nobel 1996, Theorem 1, for regression). Three conditions are enough:

1. The number of cells is $o(n)$.
2. The logarithm of the number of ways in which the rule can divide $n$ points is $o(n)$.
3. The cells shrink, for almost every observation.

No least number of observations per cell is needed. The proof takes the worst case over all partitions, since the sample is "used twice", once for the cells and once for the heights. For $k$ intervals condition 2 follows from condition 1, since the logarithm is about $k\log\frac{en}k$.
So the best regression tree with $k_n\to\infty$ leaves is consistent if $k_n=o(n/\log n)$ (Nobel 1996, Theorem 7, bounded responses).

*The link to our prices.* This count of partitions is $\log\frac{en}k$ per bin. The [critical price](../oracle/entries/width-and-price.md) is $2\log\frac nk$ to first order, with $k$ of order $n^{1/3}$ bins and a least width near $1/n$. It is twice the same logarithm. Nobel needs it only to be small against $n/k$, for consistency. We need its constant, for the loss.

## Freedom: nats, runs and fixed fractions

*A second search, 31 December 2026, for the entry [How much freedom does hindsight need](../oracle/entries/freedom.md). Marks as above.*

| Our statement | Closest earlier result | Verdict |
|---|---|---|
| With $o(n^{1/3})$ nats hindsight gains nothing to first order | **O** Xu and Raginsky, [arXiv:1705.07809](https://arxiv.org/abs/1705.07809), Lemma 1, p. 3: a choice that carries $I$ nats about noise of size $\sigma$ gains at most $\sigma\sqrt{2I}$ | The tool is known. The threshold for partitions: not found |
| The curve of loss against nats, starting with infinite slope | **O** Zhu and Lafferty, [arXiv:1503.07368](https://arxiv.org/abs/1503.07368), pp. 1–2: a sharp curve of minimax risk against bits, for Sobolev classes. There the estimator is stored in bits, and few bits hurt. **O** Kipnis, Rini and Goldsmith, [arXiv:1602.02201](https://arxiv.org/abs/1602.02201), pp. 1–3: the *data* are stored in bits | Other problems. In ours the heights are free, and bits only choose the partition. Not found |
| A list of $e^b$ partitions does as well as $b$ nats, at both ends of the curve | Shannon's source coding theorem gives this kind of statement for independent blocks, and our proof for few nats [uses it](../oracle/notes/small-rate.md) | The idea is known. Equality at every rate is open in our entry, and this theorem is the natural tool |
| $\log(4q)$ nats per cut for trees with $q$ fractions | **O** Cohen and Mirebeau, [arXiv:1101.1587](https://arxiv.org/abs/1101.1587), p. 7: a dyadic partition with $N$ cells takes $2N$ bits. Earlier, **O** [Cohen, Dahmen, Daubechies and DeVore (2001)](https://doi.org/10.1006/acha.2001.0336), Lemma 6.1, p. 211: two bits per node of a binary tree, up to a term for the roots. [Birman and Solomyak (1967)](https://doi.org/10.1070/sm1967v002n03abeh002343), Lemma 2.3, p. 301, counts such partitions | The count is known. What it costs in loss: not found |
| Halving is worse than free cuts by a constant factor | **O** Cohen and Mirebeau, Theorems 2.2 and 2.3, pp. 6 and 8: without noise, in the sup norm, both have order $N^{-1}$. For halving the proof has a constant that is not sharp, and needs slightly more than $f'\in L^1$. Earlier, **O** [Birman and Solomyak (1967)](https://doi.org/10.1070/sm1967v002n03abeh002343), Theorem 3.1, p. 305: the order $N^{-1}$ in the sup norm for $f'\in L^p$, $p>1$, by repeated halving. **O** [Cohen, Dahmen, Daubechies and DeVore (2001)](https://doi.org/10.1006/acha.2001.0336), Corollary 4.2, pp. 207–209: for wavelets, terms on a tree do as well as free terms, in order, over Besov balls above the critical line | The order is known. Sharp constants with noise: not found |
| The loss for halving oscillates in $\log n$. It converges unless all pieces are powers of one number | **O** Keßeböhmer and Niemann (December 2026), [arXiv:2612.20693](https://arxiv.org/abs/2612.20693), Example 3.13, pp. 15–16: the least number of cells with local error below $1/x$ has the same two cases, by the renewal theorem. Halving with uniform mass oscillates. In their Example 3.14, p. 16, one smooth density has a limit even for halving. **O** Janson and Neininger, [arXiv:math/0609350](https://arxiv.org/abs/math/0609350), Example 8.1, p. 35, for fragmentation | **Partly known.** The two cases are known without noise. For the loss of an oracle that sees the sample: not found |
| A limited number of runs of equal bins | Nothing beyond the [bin counts](irregular-count/README.md) | Not found |

**On the smooth example.** Their Example 3.14 does not contradict our result that halving has no limit for $f=\alpha+cx$. It is about another quantity, and one chosen density. There $f$ falls from 2 to $\frac12$, and the local error of an interval of length $l$ is close to $fl^2$. So the phase runs through exactly one full period.
It does show that oscillation depends on $f$, and that "halving oscillates" is not true for every density and every criterion.

**The best fixed bins again.** **O** Li, Guo and Munk, [arXiv:1708.03942](https://arxiv.org/abs/1708.03942), call the best partition fixed before the data the *oracle* (Theorem 4, p. 17). That is our $K$, not our $C$. For $f(x)=x$ with Gaussian noise their Example 2, p. 17, gives the constant as $(6^{2/3}+6^{-1/3})/12\approx0.321$.
By our calculation this is a slip. With $m=(n/6)^{1/3}$ bins the loss is $\frac1{12m^2}+\frac mn=(\frac{6^{2/3}}{12}+6^{-1/3})n^{-2/3}$, which is $0.8255\,n^{-2/3}$, that is $K$.

**Free knots for a Brownian path.** The constant of Creutzig, Müller-Gronbach and Ritter in the sup norm is now explicit for free lines: **O** Chen (2026), [arXiv:2609.08068](https://arxiv.org/abs/2609.08068), Theorem 1.2, p. 2, has $\mathbb E\tau=40\zeta(3)/\pi^2-\frac43\approx3.538$. It does not help with $C$, since the cost is another.

## To fetch

Not opened: see [Papers to fetch](to-fetch.md). For trees that is Breiman et al. (1984) and Coifman and Donoho (1995). Of Creutzig and Lifshits (2008) only the first two pages were at hand, with the theorem but not its proof. Two more are not on that list, since they concern only issue 3: Breiman (1996), [10.1007/BF00058655](https://doi.org/10.1007/BF00058655), and Blum et al. (2016), [10.1016/j.cor.2015.10.014](https://doi.org/10.1016/j.cor.2015.10.014).

Not checked: Klemelä and Engel (see the earlier check), and [wild binary segmentation](https://arxiv.org/abs/1411.0858).
