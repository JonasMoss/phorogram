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
Full texts came from arXiv, and for Aistleitner and Hofer, Binev and DeVore, Bühlmann and Yu, Coifman and Donoho, Donoho, Donoho and Johnstone, Gey and Nédélec, Ishwaran, Kakutani, Kanazawa, Nobel (1996) and Scott from the owner's library. Pages of these are the printed ones, except for Ishwaran. Earlier checks, not repeated here: [trees](../oracle/notes/split-literature-trees.md), [Kakutani](../oracle/notes/split-literature-kakutani.md), [CART and width](../oracle/notes/cart-width-literature.md), [bin counts](irregular-count/README.md).

## Our statements

| Our statement | Closest earlier result | Verdict |
|---|---|---|
| **F4.** Even the best pruning of CART has rate $n^{-2/3}$ only if leaves have width of order $n^{-1/3}$, or order $n^{2/3}$ observations ([draft](../oracle/note/cart-width.pdf)) | **O** Xu, Cai and Tan, [arXiv:2608.15649](https://arxiv.org/abs/2608.15649). Theorem 6.1, p. 17: for $f(x)=\sqrt x$ no single least leaf size is right at both ends. Theorem 7.2, p. 19: end cuts persist when $f$ is not constant but its variation in the cell is below the noise. Remark 7.3 leaves a lower bound for the grown tree open, for risk at a point. **O** Zhang, Ji and Bradic, [arXiv:2402.11228](https://arxiv.org/abs/2402.11228), Theorem 2.2, p. 10: for median cuts, leaves with order $n^{2/3}$ observations are enough | **Partly known.** Equivalence for integrated loss over all prunings: not found |
| **F4.** With smaller leaves the loss grows by at least $(\log\log)^{2/3}$, and the best pruning reaches this for all real cuts ([draft](../oracle/note/cart-limits.pdf)) | **O** Cattaneo, Klusowski and Tian, [arXiv:2211.10805](https://arxiv.org/abs/2211.10805). Theorem 4.2, p. 9: a factor $\sqrt{\log\log n}$ in the error of a stump at a point, for constant $f$. **O** Gao, Han and Zhang, [arXiv:1705.06386](https://arxiv.org/abs/1705.06386), p. 2: minimax risk $\sigma^2k\log\log(16n/k)$ for monotone steps with $k\ge2$ pieces. **O** Cattaneo, Klusowski and Yu, [arXiv:2509.11381](https://arxiv.org/abs/2509.11381), Theorem 1, pp. 10–11: $\sqrt{\log\log n}$ in the largest error, constant effect | **Partly known.** The source of the factor is known. The power $2/3$ for prunings: not found |
| End-cut preference itself | **S** Morgan and Messenger (1973), and Breiman et al. (1984), Theorem 11.1. **O** Ishwaran (2015), [doi](https://doi.org/10.1007/s10994-014-5451-2), Theorem 4, p. 13 of the file, restates the latter for independent noise. He defends end cuts in deep forest trees, since they keep the sample large (pp. 3 and 5), and says nothing on pruning them away. **O** 2211.10805, Theorem 4.1, p. 8: the first cut has between $n^a$ and $n^b$ observations on one side with probability bounded below. **O** Fedchenko, [arXiv:2612.46357](https://arxiv.org/abs/2612.46357), Corollary 1, p. 12: $P(\hat m\le n^c)\to c$, where $\hat m$ is the smaller side | **Known** |
| **F6.** Greedy splitting with known $f$ and empirical heights has rate $n^{-2/3}$ from one bin ([note](../oracle/notes/greedy-one-bin.md), Theorem 2) | **O** Mazumder and Wang, [arXiv:2310.17114](https://arxiv.org/abs/2310.17114), Theorem 2.3, p. 6, and Example 2.1, p. 7: CART of chosen depth has rate $n^{-2/3}$ up to logarithms for linear $f$ and uniform $X$. **O** 2608.15649, Theorem 3.1, p. 9: stopping when the gain is below $C\log n/n$ gives $(\log n/n)^{1/3}$ at every point where $f$ is Lipschitz, if each cell has a cut that removes a fixed share of its variance. **O** Binev and DeVore (2004), [doi](https://doi.org/10.1007/s00211-003-0493-6), Theorems 4.4 and 5.2, pp. 201 and 204: without noise and with fixed cuts such as halving, a corrected greedy rule is within a constant of the best tree, [see below](#binev-and-devore-nearly-best-trees). **O** Nobel (1997), [doi](https://doi.org/10.1109/18.605573), author's manuscript, Theorems 2 and 4, pp. 12–13: greedy splitting without noise in the heights is consistent, no rate. **O** Vu and Watson (2026), [arXiv:2605.11841](https://arxiv.org/abs/2605.11841), Theorem 4.1, p. 5: cuts judged by the known function, heights from data, no logarithm, for a class defined by a forest and a preset number of leaves. **O** Devroye and Hamdan, [arXiv:2203.08006](https://arxiv.org/abs/2203.08006), Theorem 2, p. 5: no logarithm from the sample alone, $L^1$, bounded decreasing densities, midpoint cuts | **Partly known.** Known $f$ and no logarithm: Vu and Watson, under a strong assumption. The same for Lipschitz densities and without a stopping parameter: not found |
| Greedy cuts of $f$ itself solve $f(u)=\frac12(m_1+m_2)$ and share $\int\lvert f'\rvert^{2/3}$ equally (Theorem 1 there) | **O** Banerjee and McKeague (2007), [arXiv:0708.1820](https://arxiv.org/abs/0708.1820), p. 4: the same equation for the best stump. **O** Mirebeau and Cohen, [arXiv:1101.1452](https://arxiv.org/abs/1101.1452), Theorem 4.1, p. 14: greedy bisection of triangles is asymptotically optimal up to a constant, for convex $f$ and linear pieces. The density $\lvert f'\rvert^{2/3}$ of the best knots is classical ([Barrow and Smith](README.md#closest-results)) | **Partly known.** The equation is known. The equal sharing by greedy cuts: not found |
| **Oracle.** The best partition for the sample has loss $C n^{-2/3}\int(f\lvert f'\rvert)^{2/3}$ with $C\approx0.22$, against $0.83$ for bins fixed in advance ([entry](../oracle/entries/oracle-loss.md)) | $0.8255$ is [Kogure's](README.md#closest-results). **O** Donoho and Johnstone (1994), [doi](https://doi.org/10.1093/biomet/81.3.425), p. 428: an oracle that knows $f$ picks the partition. The ideal risk is an infimum of risks, so the partition does not see the noise. **O** Kanazawa (1992), [doi](https://doi.org/10.1214/aos/1176348523), Theorem 1, p. 296: a constant for Hellinger distance, with cuts at order statistics of fixed rank. **O** Boysen et al. (2009), [arXiv:0902.4838](https://arxiv.org/abs/0902.4838), Theorem 2 and Example 2, p. 8: least squares with a price per jump has rate $(\log n/n)^{1/3}$ in $L^2$ for Lipschitz $f$, no constant | $0.83$ **known**. $0.22$ **not found** |
| The Brownian problem behind $C$ | **O** Creutzig, Müller-Gronbach and Ritter (2007), [arXiv:math/0612313](https://arxiv.org/abs/math/0612313), Theorem 2, p. 3: a Brownian path by $k$ polynomial pieces, knots chosen from the path. An exact constant in the sup norm, by iid stopping times. For $L_p$, $p<\infty$, two bounds with different constants. **O** Kon and Plaskota (2005), [doi](https://doi.org/10.1016/j.jco.2004.11.001), Theorem 4, p. 223, and **O** (first two pages only) Creutzig and Lifshits (2008), [doi](https://doi.org/10.1007/978-3-540-74496-2_10), Theorem 1, p. 196: orders only. In all three the path is the target and there is no noise. **O** Lifshits and Podchishchailov, [arXiv:2411.04690](https://arxiv.org/abs/2411.04690), Theorem 1.1, p. 6: explicit law of the slope of a taut string along a Wiener path. **O** Slassi, [arXiv:1308.0505](https://arxiv.org/abs/1308.0505), Theorem 2, p. 7: an exact constant in the sup norm for diffusions, knots chosen from the path. **O** Kabluchko and Lifshits (2015), [arXiv:1506.08369](https://arxiv.org/abs/1506.08369), Theorem 3.1, p. 12: the least of $\int(f-W)^2+f'^2$ over smooth $f$ | $C$ **not found.** Another cost, and no scaling links the two. The smoothing step in our [bounds on $C$](../oracle/notes/brownian-constant.md#3a-two-bounds-from-smoothing-the-path) is **known** (Kabluchko and Lifshits) |
| **Attainment.** A rule from the sample matches the oracle with factor one ([entry](../oracle/entries/attainment.md)) | **O** Donoho and Johnstone (1994), Theorem 5 and pp. 442–443: within a factor of order $\log^2n$ of the ideal risk for piecewise polynomials, by wavelets. They know of no such result for direct piecewise fits. **O** Donoho (1997), [doi](https://doi.org/10.1214/aos/1069362377), Theorem 7.2, p. 1885: dyadic CART within a factor of order $\log N$ of its ideal risk. **O** Chatterjee and Goswami, [arXiv:1911.11562](https://arxiv.org/abs/1911.11562), Theorem 2.1, p. 12: factor $(1+\delta)/(1-\delta)$, but with a price of order $\log N$ per piece. **O** Kon and Plaskota (2005), Theorem 1, p. 216, and Corollary 1, p. 218: for random $f$ with a known prior, the best approximation of the posterior centre is within a factor 4 of the best rule from the same data. Factor one is known for [small families](../oracle/notes/split-literature-trees.md#e-the-tree-closest-to-a-pilot-attains-the-oracles-limit). **O** Hall, Kerkyacharian and Picard (1999), [doi](https://doi.org/10.1016/S0167-7152%2898%2900282-X), Theorem, p. 418: for a fixed function in regression, smooth wavelets kept in blocks match the ideal risk with factor one. That ideal does not see the noise, and Haar wavelets are excluded | **Partly known.** For all partitions: not found |
| **F7.** One shift of the dyadic grid, chosen with hindsight, does not beat the bound for halving ([note](../oracle/notes/translated-haar.md)) | **O** Simonoff and Udina (1997), [doi](https://doi.org/10.1016/S0167-9473(96)00040-0), p. 2 of the working paper: the anchor of equal bins has a lower-order effect on MISE, quoted as known. Their own subject is an index for how the picture changes with the anchor. **O** Arlot and Genuer, [arXiv:1407.3939](https://arxiv.org/abs/1407.3939), p. 11: a random shift of equal bins leaves the leading bias unchanged. **O** Coifman and Donoho (1995), [doi](https://doi.org/10.1007/978-1-4612-2544-7_9), p. 127 and section 3.4.1, pp. 144–145: they choose one best shift from noisy data, and believe that it usually is not enough. No theorem, [see below](#coifman-and-donoho-one-best-shift) | **Partly known** for shifts not chosen from the noise. That one shift is not enough is their belief, for another reason. A bound, or hindsight: not found |
| **Forests.** Averaging blind histograms gives $n^{-4/5}$, the ends need care, and about $m^2$ trees are needed ([note](../forest/notes/forests.md)) | **O** Arlot and Genuer: $n^{-4/5}$ away from the ends, pp. 12–13. Border effects, p. 11. $q\ge k^2$ trees suffice, pp. 14 and 16. **O** Genuer, [arXiv:1006.2980](https://arxiv.org/abs/1006.2980), Theorem 2, p. 10: variance at most $\frac34$ of a tree's. **O** Scott (1985), [doi](https://doi.org/10.1214/aos/1176349654), Theorem 1, p. 1028: integrated risk of averages over equal shifts, for smooth densities on the line. **O** Coifman and Donoho (1995), [doi](https://doi.org/10.1007/978-1-4612-2544-7_9), section 4.3, p. 148, stated without proof: in regression at equally spaced points, for $f\in C^\alpha$ with $1<\alpha<2$, thresholded Haar fits averaged over all shifts have mean squared error of order $(\log n/n)^{2\alpha/(2\alpha+1)}$, and one fit $(\log n/n)^{2/3}$ | **Known** for regression with equal or uniform random cuts. Bins narrowed at the ends to repair the rate: not found |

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

Zhao, Krishnaiah and Chen ([1990](https://doi.org/10.1137/1135057), **O**), Theorem 1, p. 398, had this before for densities and cells that are intervals, with conditions 1 and 3. For squared error their Theorem 2 also asks that $n$ times the least width tends to infinity.

*The link to our prices.* This count of partitions is $\log\frac{en}k$ per bin. The [critical price](../oracle/entries/width-and-price.md) is $2\log\frac nk$ to first order, with $k$ of order $n^{1/3}$ bins and a least width near $1/n$. It is twice the same logarithm. Nobel needs it only to be small against $n/k$, for consistency. We need its constant, for the loss.

## Binev and DeVore: nearly best trees

*[Binev and DeVore (2004)](https://doi.org/10.1007/s00211-003-0493-6), read: pp. 193–209, with the proofs of Theorems 4.4 and 5.2. Of section 7, on finite elements, only the statements.*

**Setting.** How a cell is cut is fixed, into at most $K$ parts. Only *which* cells are cut may depend on $f$ (p. 195). Each cell has an error $e$, and a tree $T$ with $N(T)$ cuts has the error $E(T)$, the sum over its leaves. $E_m$ is the least error with $m$ cuts. Example: $e$ is the $p$-th power of the least $L_p$ error on the cell by polynomials of a fixed degree (Theorem 6.1, p. 209).
For $p=2$, degree zero and one dimension these are step functions and our bias.

| | First rule (pp. 198–202) | Second rule (pp. 202–206) |
|:--|:--|:--|
| It cuts | every cell whose corrected error exceeds a threshold $t$ | the cells with the largest corrected error, in rounds |
| Needed of $e$ | the parts of a cell have together at most its error (4.1) | the leaves of any tree under a cell have together at most $C_0$ times its error (5.1) |
| Result | $E(T)\le2(K+1)E_m$ with $m=\lfloor N(T)/2\rfloor$ (Theorem 4.4, p. 201) | $E(T)\le CE_m$ for $m\le N(T)/(2K+2)$ (Theorem 5.2, p. 204). $C$ is not stated. The proof gives $2(K+2)C_0^2$ |
| Cost | $e$ is computed for at most $N_0+KN(T)$ cells, with $N_0$ cells at the start | at most $C(N(T)+N_0)$ operations, if cells are sorted into classes by powers of two (Remark 5.3, p. 206) |

For halving, $K=2$: the first rule has at most 6 times the error of the best tree with half as many cuts. The second has $C=8$ if $C_0=1$, against a sixth of the cuts.

**Why corrected.** Cutting every cell with a large error can fail, since a cut need not lower the error (p. 198). So a cell inherits a penalty from cuts above it that gained little.

**Against ours.**

* *Exact search.* They note that there are exponentially many trees with $m$ cuts (pp. 194 and 197). In a given finite tree, with loss summed over leaves, a [recursion from the leaves up](../oracle/entries/freedom.md#pruning-is-worth-little) finds the best pruning exactly, in one step per node. It has to visit the whole tree. Their rules visit only what they cut, and lose a constant.
* *Noise.* Their theorems do not cover the loss for a sample. There a cut can raise the loss, and the noise summed over the leaves grows with the number of cuts. So both conditions on $e$ fail.
* *Greedy splitting.* [Ours](../oracle/entries/greedy.md) chooses the place of each cut, uses no correction, and includes the noise. Their result has explicit constants, which our Theorem 1 there lacks, but for the bias only.

## Coifman and Donoho: one best shift

*[Coifman and Donoho (1995)](https://doi.org/10.1007/978-1-4612-2544-7_9), pp. 125–150. Read: pp. 125–128 and 144–149. The examples and the code were only skimmed.*

* **The idea of one best shift is in the paper.** One could choose the shift by optimization (p. 127). Section 3.4.1, pp. 144–145, has an algorithm. For a criterion that adds up over the wavelet coefficients it finds the best of all $n$ circular shifts in order $n\log n$ time.
  One criterion is $\sum\min(v^2,\lambda^2\sigma^2)$ over the *noisy* coefficients $v$, with $\lambda^2=2\log(n\log_2n)$.
* **They do not recommend it.** "[W]e believe that it is usually the case that a single best shift is not suitable" (p. 145). The best shift for one jump may be the worst for another (p. 127). So they average over shifts instead.
* **What it has in common with F7.** The conclusion, in words. Their reason is that jumps in the signal compete. Ours is that one shift is too little choice against the noise in order $n^{1/3}$ places, and it holds for smooth $f$ without jumps. Their shift sees only the data, ours also $f$. They have no bound and no theorem on the best shift.

## Freedom: nats, runs and fixed fractions

*A second search, 31 December 2026, for the entry [How much freedom does hindsight need](../oracle/entries/freedom.md). Marks as above.*

| Our statement | Closest earlier result | Verdict |
|---|---|---|
| With $o(n^{1/3})$ nats hindsight gains nothing to first order | **O** Xu and Raginsky, [arXiv:1705.07809](https://arxiv.org/abs/1705.07809), Lemma 1, p. 3: a choice that carries $I$ nats about noise of size $\sigma$ gains at most $\sigma\sqrt{2I}$ | The tool is known. The threshold for partitions: not found |
| The curve of loss against nats, starting with infinite slope | **O** Zhu and Lafferty, [arXiv:1503.07368](https://arxiv.org/abs/1503.07368), pp. 1–2: a sharp curve of minimax risk against bits, for Sobolev classes. There the estimator is stored in bits, and few bits hurt. **O** Kipnis, Rini and Goldsmith, [arXiv:1602.02201](https://arxiv.org/abs/1602.02201), pp. 1–3: the *data* are stored in bits | Other problems. In ours the heights are free, and bits only choose the partition. Not found |
| A list of $e^b$ partitions does as well as $b$ nats, at every budget ([Proposition 2](../oracle/simplify/other-views.md#lists-do-as-well-as-descriptions)) | **O** Li and El Gamal, [arXiv:1701.02827](https://arxiv.org/abs/1701.02827), Theorem 1, p. 2, and p. 6: a description can be coded in $I+\log(I+1)+O(1)$ bits for any source, and block by block also with fixed length. **O** Kostina and Verdú, [arXiv:1102.3944](https://arxiv.org/abs/1102.3944), Theorem 1, p. 3: the random coding bound for any source | **Corollary**, once the problem is cut into independent blocks. The cutting is ours ([check of 2 January 2027](../oracle/reviews/novelty-views.md#1-lists-and-descriptions)) |
| $\log(4q)$ nats per cut for trees with $q$ fractions | **O** Cohen and Mirebeau, [arXiv:1101.1587](https://arxiv.org/abs/1101.1587), p. 7: a dyadic partition with $N$ cells takes $2N$ bits. Earlier, **O** [Cohen, Dahmen, Daubechies and DeVore (2001)](https://doi.org/10.1006/acha.2001.0336), Lemma 6.1, p. 211: two bits per node of a binary tree, up to a term for the roots. [Birman and Solomyak (1967)](https://doi.org/10.1070/sm1967v002n03abeh002343), Lemma 2.3, p. 301, counts such partitions | The count is known. What it costs in loss: not found |
| Halving is worse than free cuts by a constant factor | **O** Cohen and Mirebeau, Theorems 2.2 and 2.3, pp. 6 and 8: without noise, in the sup norm, both have order $N^{-1}$. For halving the proof has a constant that is not sharp, and needs slightly more than $f'\in L^1$. Earlier, **O** [Birman and Solomyak (1967)](https://doi.org/10.1070/sm1967v002n03abeh002343), Theorem 3.1, p. 305: the order $N^{-1}$ in the sup norm for $f'\in L^p$, $p>1$, by repeated halving. **O** [Cohen, Dahmen, Daubechies and DeVore (2001)](https://doi.org/10.1006/acha.2001.0336), Corollary 4.2, pp. 207–209: for wavelets, terms on a tree do as well as free terms, in order, over Besov balls above the critical line | The order is known. Sharp constants with noise: not found |
| The loss for halving oscillates in $\log n$. It converges unless all pieces are powers of one number | **O** Keßeböhmer and Niemann (December 2026), [arXiv:2612.20693](https://arxiv.org/abs/2612.20693), Example 3.13, pp. 15–16: the least number of cells with local error below $1/x$ has the same two cases, by the renewal theorem. Halving with uniform mass oscillates. In their Example 3.14, p. 16, one smooth density has a limit even for halving. **O** Janson and Neininger, [arXiv:math/0609350](https://arxiv.org/abs/math/0609350), Example 8.1, p. 35, for fragmentation | **Partly known.** The two cases are known without noise. For the loss of an oracle that sees the sample: not found |
| A limited number of runs of equal bins | Nothing beyond the [bin counts](irregular-count/README.md) | Not found |

**On the smooth example.** Their Example 3.14 does not contradict our result that halving has no limit for $f=\alpha+cx$. It is about another quantity, and one chosen density. There $f$ falls from 2 to $\frac12$, and the local error of an interval of length $l$ is close to $fl^2$. So the phase runs through exactly one full period.
It does show that oscillation depends on $f$, and that "halving oscillates" is not true for every density and every criterion.

**The best fixed bins again.** **O** Li, Guo and Munk, [arXiv:1708.03942](https://arxiv.org/abs/1708.03942), call the best partition fixed before the data the *oracle* (Theorem 4, p. 17). That is our $K$, not our $C$. For $f(x)=x$ with Gaussian noise their Example 2, p. 17, gives the constant as $(6^{2/3}+6^{-1/3})/12\approx0.321$.
By our calculation this is a slip. With $m=(n/6)^{1/3}$ bins the loss is $\frac1{12m^2}+\frac mn=(\frac{6^{2/3}}{12}+6^{-1/3})n^{-2/3}$, which is $0.8255\,n^{-2/3}$, that is $K$.

**How fast the limit is reached** (2 January 2027). **O** Koo and Lee, [arXiv:math/0609382](https://arxiv.org/abs/math/0609382), Theorem 4, p. 20: rates for the mean of Euclidean functionals such as tours through random points, for Hölder densities, by blocks. **O** Kulikov and Lopuhaä, [arXiv:math/0602244](https://arxiv.org/abs/math/0602244), Theorem 1.1, p. 3: for the Grenander estimator the centring error is $o(n^{-1/6})$. A rate for the best partition was not found ([check](../oracle/reviews/novelty-views.md#3-the-rate)).

**Free knots for a Brownian path.** The constant of Creutzig, Müller-Gronbach and Ritter in the sup norm is now explicit for free lines: **O** Chen (2026), [arXiv:2609.08068](https://arxiv.org/abs/2609.08068), Theorem 1.2, p. 2, has $\mathbb E\tau=40\zeta(3)/\pi^2-\frac43\approx3.538$. It does not help with $C$, since the cost is another.

## Later papers that cite these

*Search of 1 January 2027 by an AI agent, in OpenAlex and partly Semantic Scholar.* It listed the papers that cite Banerjee and McKeague (2007), Binev and DeVore (2004), Cattaneo, Klusowski and Tian, Chatterjee and Goswami, Donoho (1997), Gey and Nédélec (2005), Ishwaran (2015), Mazumder and Wang, Miftachov and Reiß, Nobel (1996), Ram and Gray (2011) and Xu, Cai and Tan, and screened them by title, mostly also by abstract.
Of the papers that cite Bühlmann and Yu (2002) only those with one of 14 key words were screened. A few records could not be retrieved. Google Scholar and MathSciNet were not searched.
What it found is in the table. The theorems cited there were then looked up again in the papers. Not found: the equivalence and the power $\frac23$ in F4, a limiting constant for greedy splitting, and exact constants for halving, for shifted dyadic grids or for a few cut fractions.

For hindsight the search took the papers that cite Kogure (1987), Kanazawa (1988, 1992, 1993), Creutzig, Müller-Gronbach and Ritter (2007), Kon and Plaskota (2005), Lerasle (2012), Li, Munk, Sieling and Walther (2020), Rozenholc, Mildenberger and Gather (2010) and Boysen et al. (2009), by title, and looked closer where a title fitted.
Of the 9132 papers that cite Donoho and Johnstone (1994) only those with certain key words were screened. For 6185 of them no abstract was at hand, so a plain title would have hidden a close paper.
Not found: $C$ or its Brownian form, factor one over all partitions, and a limit, order or variance for the number of bins of the best partition. The closest on factor one is Navarro and Saumard (2017), [arXiv:1505.05654](https://arxiv.org/abs/1505.05654) **O**, pp. 8–9: regression, and a list of models of polynomial size, as in Lerasle and in Celisse.

One doubt about Vu and Watson, which no human has checked: in the worked example for their main assumption, the number of cuts in a block seems to depend on the size of the tree, while the induction in their proof seems to need one number.

## Minimax risk and trees

*Search of 2 January 2027 by an AI agent. The verdicts and the closest results are in [the novelty check](../oracle/reviews/novelty-sample-tree.md). This is the rest.*

Citing papers, screened by title in Semantic Scholar: all that cite Akakpo (2012), Autin, Freyermuth and von Sachs (2011) and Neykov (2022), and 150 of 189 that cite Cohen, Dahmen, Daubechies and DeVore (2001). In OpenAlex: those that cite Arias-Castro et al. (2008), by key words, and about 200 of 480 that cite Donoho (1993). Then OpenAlex refused access. Papers that cite Birgé and Massart (2001) were not screened.

* Soni and Haupt (2013), [arXiv:1306.4391](https://arxiv.org/abs/1306.4391) **O**: finding the support of a vector that is sparse on a tree. Estimation has only an upper bound and is deferred, pp. 25–27.
* Jia and Polyanskiy, [arXiv:2507.16734](https://arxiv.org/abs/2507.16734) **O**: relates testing and estimation over convex orthosymmetric sets. No trees.
* Raskutti, Wainwright and Yu, [arXiv:0910.2042](https://arxiv.org/abs/0910.2042) **O**: Corollary 1, (22): over $\ell_q$ balls with $0<q\le1$ the risk is of order $(\log n/n)^{1-q/2}$. At $q=\frac23$ this is our $(\log n/n)^{2/3}$.
* Castillo and Ročková, [arXiv:1910.07635](https://arxiv.org/abs/1910.07635) **O**: Theorem 2: Bayesian trees lose a real logarithm in sup norm. It comes from the prior, not from the class.
* Castillo and Mismer, [arXiv:1911.12106](https://arxiv.org/abs/1911.12106) **O**: Theorem 2: Pólya trees in sup norm, for Hölder densities bounded below.
* Agapiou, Castillo and Egels, [arXiv:2505.15543](https://arxiv.org/abs/2505.15543) **O**: only $p\ge1$, and logarithms are not tracked.
* Van der Pas and Ročková, [arXiv:1708.00078](https://arxiv.org/abs/1708.00078) **A**: nearly minimax for step functions.
* Krishnamurthy, [arXiv:1506.07902](https://arxiv.org/abs/1506.07902) **A**: recovery from a finite collection.

**O** here means that the cited statement was read, not the whole paper.

## Opened, and not close to ours

* Breiman (1996), *Some properties of splitting criteria*, [doi](https://doi.org/10.1007/BF00117831): for classification with no limit on the possible splits, the Gini criterion sends the largest class to one side and entropy balances the two sides (sections 2 and 3). Nothing on ordered values or end cuts.
* Prandoni and Vetterli (1999), [doi](https://doi.org/10.1098/rsta.1999.0449): upper bounds on the error against the number of bits, for signals that are piecewise polynomials. They write that they look at the rate of decay and not at the constants. Searched for its main results, not read whole.
* Kempe (2004), thesis, [doi](https://doi.org/10.5282/edoc.2334): least squares with a price $\gamma_n$ per jump finds any $f\in L^2[0,1]$ in regression, if $\gamma_n\to0$ and $n\gamma_n/\log n\to\infty$ (Theorem 12.0.5, p. 135). No constant. Searched for its theorems, not read whole.

## To fetch

Not opened: see [Papers to fetch](to-fetch.md). For trees that is Breiman et al. (1984). Of Creutzig and Lifshits (2008) only the first two pages were at hand, with the theorem but not its proof. Two more are not on that list, since they concern only issue 3: Breiman (1996), [10.1007/BF00058655](https://doi.org/10.1007/BF00058655), and Blum et al. (2016), [10.1016/j.cor.2015.10.014](https://doi.org/10.1016/j.cor.2015.10.014).

Not checked: Klemelä and Engel (see the earlier check), and [wild binary segmentation](https://arxiv.org/abs/1411.0858).
