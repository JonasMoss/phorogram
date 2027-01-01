# Earlier work on tree histograms and their constants

*By an AI agent. No human has checked this note.* The claims are in [split-constants.md](split-constants.md), [split-rate.md](split-rate.md), [split-patterns.md](split-patterns.md), [haar-risk-lean.md](haar-risk-lean.md) and [the entry on matching the oracle](../entries/attainment.md#2-one-pilot-for-many-partition-classes). The splitting and renewal literature has [its own note](split-literature-kakutani.md).

**Contents.** What published methods do and how they compare with our constants: [section F](#f-what-the-methods-do). Whether our own results were known: sections A to E.

**What was read.**

| How | Sources |
|:--|:--|
| Whole paper, as text extracted from the PDF, with some damaged formulas | Engel (1994, 1997), Kogure (1987), Kanazawa (1988, 1992), Schmidberger and Frank, Mohlin, Cho and Fryzlewicz, Klemelä (2009) |
| The parts on the algorithm | Ram and Gray, Blanchard et al., Donoho (1997), Davies and Kovac (2004), Li et al., Gey and Nédélec |
| Relevant sections, found by searching the text | Donoho and Johnstone (1998), Hall and Patil (1995), Chatterjee and Goswami, Kolaczyk and Nowak, Cai, Castillo and Ročková, Jeong and Ročková, Boysen et al., Arlot and Lerasle, Slassi, Janson, Janson and Neininger |
| Abstract or introduction | Gach, Nickl and Spokoiny, Cattaneo, Klusowski and Tian, Devroye and Hamdan, Dunlap, Xu, Ghosh and Tan |
| Abstract or search summary only | Nobel, Fryzlewicz (2007), Pötzelberger |

"Nothing found" below means a limited search, not a proof of novelty.

## A. One constant for a finite menu of cuts

**Verdict: partly known. The local factor $(f|f'|)^{2/3}$ and the lattice condition are known. We found no earlier sharp constant for the best tree histogram.**

* **Kogure (1987, 1989)** has the same functional for partitions fixed before the data: $\inf_PR_n(P)\sim\frac32 6^{-1/3}n^{-2/3}\int|ff'|^{2/3}$, where $\frac32 6^{-1/3}=0.8255$. It assumes more smoothness than $H^1$. There is no tree, and the partition does not see the sample.
* **Mohlin (2018)**, *Asymptotically optimal regression trees*, describes the cells that minimize the asymptotic MSE at a point, with rate $n^{-2/3}$. The cells are free and not tied to a menu, and there is no constant for restricted cuts.
* **Trees with midpoint cuts.** Donoho (1997), Blanchard et al. (2007), Klemelä (2009), Chatterjee and Goswami ([arXiv:1911.11562](https://arxiv.org/abs/1911.11562)) and Kolaczyk and Nowak ([arXiv:math/0406424](https://arxiv.org/abs/math/0406424)) give oracle inequalities and rates. In the parts we saw the constants are not sharp and the logarithms often remain.
* **Lattice or not.** Janson and Neininger ([arXiv:math/0609350](https://arxiv.org/abs/math/0609350), Example 8.1) have the same condition for the number of pieces in a fragmentation. There is no optimization.
* **Brownian limit problem.** Boysen et al. ([arXiv:0902.4838](https://arxiv.org/abs/0902.4838)) give consistency and rates for least squares with a price per jump, not constants. Slassi ([arXiv:1308.0505](https://arxiv.org/abs/1308.0505)) has sharp constants for free knots on a Brownian path, but in the uniform norm. Dunlap ([arXiv:1511.03633](https://arxiv.org/abs/1511.03633)) treats penalized total variation. We found no work on $\min\sum\bigl(\frac{|I|^3}{12}+\frac{W(I)^2}{|I|}\bigr)$.

## B. With midpoint cuts the risk oscillates

**Verdict: a periodic factor is known for minimax risk in wavelet models. For the risk at a fixed density, or for histograms, we found no earlier statement.**

* **Donoho and Johnstone (1998)**, [doi](https://doi.org/10.1214/aos/1024691081), Theorem 1 with (5), p. 882, also quoted by Cai ([arXiv:1203.4911](https://arxiv.org/abs/1203.4911), (23)). For regression with Gaussian noise $\sigma$ at $n$ points, the minimax risk over a Besov ball of radius $C$, with indices $p\le q$ and smoothness $\alpha$, is asymptotically
$$\gamma(C\sqrt n/\sigma)\,C^{2(1-r)}n^{-r},\qquad r=\frac{2\alpha}{2\alpha+1},$$
where $\gamma$ is a continuous, positive, periodic function of $\log_2(C\sqrt n/\sigma)$. The periodic factor comes from Theorems 4 and 6, pp. 890 and 895, by shifting the levels of the wavelet basis.
* **What differs.** That is a worst case over a ball, in a Gaussian model. Ours is the risk of the best tree histogram at one density. We found no statement in their paper that $\gamma$ is not constant. For halving we show this, and that linear densities have no limit.
* **Hall and Patil (1995)**, [doi](https://doi.org/10.1214/aos/1176324628), pp. 905–912 and 923–925, is the closest for a fixed density: wavelet estimates that start at resolution $p$ and keep a finer coefficient if it exceeds a threshold $\delta$ of order at least $\sqrt{\log n/n}$.
  * *At a good starting resolution there is no gain over equal bins.* By (2.8), p. 909, the risk is $\frac pn+\frac1{12p^2}\int f'^2$ to first order for the Haar basis. That is the formula for $p$ equal bins. The gain is that it also holds if $f$ has jumps (Theorem 2.2, p. 912). Since $p$ need not be a power of two, nothing oscillates.
  * *If $p$ is too small, a periodic factor appears, and it seems to be missing in print.* Proposition 2.1, pp. 910–911, gives the limit $C(\ell)$ of the risk over $\delta^{4r/(2r+1)}$ when $p^{2r+1}\delta^2\to\ell$. Here $r$ is the number of derivatives used, and $\kappa$ a constant of the wavelet. There are separate formulas for $\ell>0$ and $\ell=0$. Take $r=1$, the Haar case, and $f'$ constant, in units where $|\kappa f'|=1$.
    The formula for $\ell>0$ is then $C(\ell)=\ell^{-2/3}\sum_{i\ge0}4^{-i}\,\mathbf 1\{8^i\ell\ge1\}$. It satisfies $C(\ell/8)=C(\ell)$ for $\ell<1$, and runs between $\frac13$ and $\frac43$. The formula for $\ell=0$ is the top value, $\frac43$. So for a linear density we get oscillation where the paper states a limit. The last step of the proof (p. 925) replaces the first kept level by a real number, which is exact only if that number is on the grid $p2^i$.
    The authors do not mention oscillation. This is our reading (**Paper**, not refereed). It does not touch their main results, Theorems 2.1 and 2.2.
* Pötzelberger (search summary only) has the same split into a limit and a periodic profile for optimal quantization of self-similar measures.
* Searched without success: oscillation or log-periodicity of the risk of wavelet thresholding, dyadic histograms, tree approximation and $N$-term approximation. The exact risk study of Marron et al. (1998) was not open to us and may contain a remark.

## C. Pruning gains little, moving the edges gains much

**Verdict: the idea is known in words and in rates. We found no earlier numbers. The number 0.826 is Kogure's.**

* **Kolaczyk and Nowak**, Theorem 4, is the closest comparison. Over functions of bounded variation their risk bound is $O((\log N/N)^{2/3})$ with free recursive cuts and $O((\log^2N/N)^{2/3})$ with midpoint cuts. These are upper bounds, so they do not prove a gap.
* **Chatterjee and Goswami**, Lemma 8.3: every partition of $n$ points into $k$ intervals has a dyadic refinement with at most $Ck\log_2(n/k)$ intervals. So for step functions the known bounds for midpoint trees lose a logarithm. In our setting, a fixed $f\in H^1$, the loss is a constant factor.
* **Castillo and Ročková** ([arXiv:1910.07635](https://arxiv.org/abs/1910.07635), section 4) say that midpoint splits are a limitation because the jumps sit at fixed places. Fryzlewicz (2007) and Engel (1997) have the same motive. No constants were seen.
* **Cattaneo, Klusowski and Tian** ([arXiv:2211.10805](https://arxiv.org/abs/2211.10805)) also show that pruning may not help, but for another reason: greedy cuts near the ends of a cell give poor pointwise rates.
* Our $0.686$ is a lower bound for all balanced trees fixed in advance. It is not known to be attained. It says that pruning saves at most $17$ percent of $0.826$. Halving saves about $13$ percent, free edges $73$ percent (simulated).

## D. The price of $q$ fractions

**Verdict: nothing found.**

* **Jeong and Ročková** ([arXiv:2008.06620](https://arxiv.org/abs/2008.06620)) are closest. They let trees split only at a given finite set of points, a *split-net*, and show that the optimal rate survives if the set is dense and regular enough. The points are fixed in $[0,1]$ and not relative to the cell, and there is no price in the number of candidates.
* **Weakly balanced Haar bases** (Castillo and Ročková) also restrict the cuts, again for rates.
* Work on binning in boosted trees and on splits in data streams bounds the error of one split (search summaries only). We saw no bound for the whole tree.
* That a family with $A^N$ members of size $N$ costs a price growing with $\log A$ is standard for upper bounds in model selection (Birgé, Massart). We found no lower bound of the form $\kappa/A^2$ for the distance to the free optimum.

## E. The tree closest to a pilot attains the oracle's limit

**Verdict: the argument is standard. We found no earlier statement for tree histograms with leading factor 1.**

* The proof is the triangle inequality: $\|H_{\hat P}-f\|\le\inf_P\|H_P-f\|+2\|g-f\|$, with a pilot $g$ that is faster than $n^{-1/3}$. It should not be presented as a new idea. What it needs is a lower bound of order $n^{-2/3}$ for the oracle, which is where the limit theorem enters.
* **Leading factor 1 for realized loss** is known for cross-validation and penalties: Arlot and Lerasle ([arXiv:1210.5830](https://arxiv.org/abs/1210.5830), Theorem 5), with a remainder that grows with $\log|\mathcal M_n|$. Lerasle (2012) and Celisse (2014) assume collections of polynomial size ([earlier review](../../literature/irregular-count/README.md)). Tree collections are exponentially large, and then these remainders are not negligible.
* **For trees**, Donoho (1997), Blanchard et al. (2007) and Chatterjee and Goswami select by a penalty, without a pilot. Chatterjee and Goswami report a factor $\log N$ in Donoho's inequality. The constants of Blanchard et al. were not seen.
* **Kogure (1989)** has a rule that picks a partition from the data. The deterministic risk at the chosen partition is asymptotically the least one, which is $0.8255$ in our units.

## F. What the methods do

Write $N_I$ for the count of a bin, $w_I$ for its width, and $G=\frac{(\text{height}_1-\text{height}_2)^2}{\text{its variance under a flat density}}$ for the standardized gain of a cut. In the local model this is $(\sqrt a-Z)^2$, and a cut in the middle has $G=\frac{(N_1-N_2)^2}{N_I}$. The second half of the table is our reading and not a claim of the papers.

| Method | Cuts offered | Choice | Stops or prunes by | Closest result here |
|:--|:--|:--|:--|:--|
| Engel (1997) | middle | none | keeps a cut if it or any cut below it has $G>2$ | below the critical price 3.69, see below |
| Donoho (1997), Klemelä (2009), Blanchard et al. (2007) | middle | in one dimension none | exact pruning, a price per bin of order $\frac{\log n}n$ (Donoho and Klemelä in theory; cross-validated in the experiments of Blanchard et al.) | midpoint trees: 1.42 at the best constant price, 0.722 for the oracle |
| Ram and Gray (2011) | between any two observations | largest gain in squared error | a least count, then cost-complexity pruning, the price by leave-one-out | CART with the classical price: 2.3 to 2.6 |
| Schmidberger and Frank (2005) | just beside each observation, with a least width | largest gain in likelihood, best bin first | number of cuts by 10-fold cross-validation | stopping early: 1.8 to 2.1 |
| Unbalanced Haar (Fryzlewicz, as told by Cho and Fryzlewicz) | all, up to a fixed imbalance | largest $G$ | keeps $G>2\log n$ | the cuts of CART |
| Taut string (Davies and Kovac 2004) | all | furthest from the chord, not standardized | widest tube that passes a test of uniformity, then local squeezing | 0.664 |
| Essential histogram (Li et al. 2020) | all | fewest bins in a confidence set, exact | the level of the set | no result |
| Kanazawa (1988, 1992) | at observations | best Hellinger criterion for a given number of bins, exact | the number of bins has a formula that needs $f$ | none for this criterion |
| Kogure (1987) | equal bins inside equal blocks | none | needs $f$ | 0.8255 |

* **The taut string as a splitting rule is due to Cho and Fryzlewicz** ([arXiv:1611.08634](https://arxiv.org/abs/1611.08634), sections 2.3 and 3.1). They write the string and unbalanced Haar as the same recursion. The two differ in the factor $\frac1{\sqrt{pq}}$, which the string leaves out, and in that the string stays attached to the tube at a cut. [Adaptive splitting](adaptive-splitting.md) must cite them for this reading.
* **A price that is the same for every bin is not the same $G$ for every bin.** The noise of a bin has variance proportional to its height, so a price $\alpha$ per bin asks for $G>\alpha n/\hat f$. Ram and Gray and Klemelä use such a price. Likelihood does not have this problem to first order.

**Engel's rule at his recommended resolution is not consistent.** He starts from $2^k$ equal bins and recommends $k=\lfloor\log_2n\rfloor$ or slightly less.

*Proof (Paper, not refereed).* Let $f$ be continuous and positive on $[0,1]$ and $k=\lfloor\log_2n\rfloor$. The finest bins have mean counts between $f$ and $2f$. A finest pair with counts 0 and 3 has $(0-3)^2-2\cdot3>0$, so it is kept apart. This has a probability bounded below. The empty bin then has height 0 and loss $\int_If^2$. So the mean loss is at least a fixed share of $\int f^2$. $\square$

*Simulation* ([code](../sim/engel/engel.py), [output](../sim/engel/engel.txt)), $f=\frac12+x$. With $k=\lfloor\log_2n\rfloor$ the loss is about 0.3 to 0.5 from $n=10^3$ to $10^6$, with 0.17$n$ to 0.23$n$ bins. With $k\approx\frac12\log_2n$ it falls, but slower than $n^{-2/3}$. Exact pruning with $G>6$ instead gives 1.25 to 1.43 in our units for both $k$. This agrees with Theorem 5(b) of [grow-and-prune.md](grow-and-prune.md), where a price below 3.69 per midpoint cut has infinite cost. Engel's Table 1 is not in conflict: his losses for the normal density are what we get for $k$ near 4 to 6.

## To open in full

1. **Pötzelberger**, *The quantization error of self-similar distributions*. Closest in form to A and B.
2. **Marron, Adak, Johnstone, Neumann and Patil (1998)**. For oscillation of exact wavelet risks.
3. **Fryzlewicz (2007)**. For any numerical comparison of balanced and unbalanced bases.

Also searched, with nothing on constants for trees: Nobel (1996), Lugosi and Nobel (1996), Scott, Freedman and Diaconis, Birgé and Rozenholc, Rozenholc, Mildenberger and Gather, Kanazawa, and optional Pólya trees.
