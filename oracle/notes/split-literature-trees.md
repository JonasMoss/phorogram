# Earlier work on tree histograms and their constants

*By an AI agent. No source was read from start to finish. Only arXiv could be opened, so for these the full text was searched and the relevant sections were read: Chatterjee and Goswami, Kolaczyk and Nowak, Cai, Castillo and Ročková, Jeong and Ročková, Boysen et al., Arlot and Lerasle, Slassi, Janson, Janson and Neininger. For Gach, Nickl and Spokoiny, Cattaneo, Klusowski and Tian, Devroye and Hamdan, Dunlap, and Xu, Ghosh and Tan only the abstract or introduction was read. Donoho (1997), Donoho and Johnstone (1998), Engel, Klemelä, Blanchard et al., Nobel, Fryzlewicz, Mohlin and Pötzelberger were seen only as abstracts or search summaries. Project Euclid, Springer, Stanford, academia.edu and the Kyoto and Dortmund servers were refused. Kogure is cited from [our earlier review](../../splines/notes/literature-histograms.md). No human has checked this note.* The claims are in [split-constants.md](split-constants.md), [split-rate.md](split-rate.md), [split-patterns.md](split-patterns.md), [haar-risk-lean.md](haar-risk-lean.md) and [class-rule.md](class-rule.md). The splitting and renewal literature has [its own note](split-literature-kakutani.md).

"Nothing found" below means a limited search, not a proof of novelty.

## A. One constant for a finite menu of cuts

**Verdict: partly known. The local factor $(f|f'|)^{2/3}$ and the lattice condition are known. We found no earlier sharp constant for the best tree histogram.**

* **Kogure (1987, 1989)** has the same functional for partitions fixed before the data: $\inf_PR_n(P)\sim\frac32 6^{-1/3}n^{-2/3}\int|ff'|^{2/3}$, where $\frac32 6^{-1/3}=0.8255$. It assumes more smoothness than $H^1$. There is no tree, and the partition does not see the sample.
* **Mohlin (2018)**, *Asymptotically optimal regression trees* (search summary only), describes the trees that minimize the asymptotic MISE, with rate $n^{-2/3}$. As far as the summary shows, the cells are free and not tied to a menu.
* **Trees with midpoint cuts.** Donoho (1997), Blanchard et al. (2007), Klemelä (2009), Chatterjee and Goswami ([arXiv:1911.11562](https://arxiv.org/abs/1911.11562)) and Kolaczyk and Nowak ([arXiv:math/0406424](https://arxiv.org/abs/math/0406424)) give oracle inequalities and rates. In the parts we saw the constants are not sharp and the logarithms often remain.
* **Lattice or not.** Janson and Neininger ([arXiv:math/0609350](https://arxiv.org/abs/math/0609350), Example 8.1) have the same condition for the number of pieces in a fragmentation. There is no optimization.
* **Brownian limit problem.** Boysen et al. ([arXiv:0902.4838](https://arxiv.org/abs/0902.4838)) give consistency and rates for least squares with a price per jump, not constants. Slassi ([arXiv:1308.0505](https://arxiv.org/abs/1308.0505)) has sharp constants for free knots on a Brownian path, but in the uniform norm. Dunlap ([arXiv:1511.03633](https://arxiv.org/abs/1511.03633)) treats penalized total variation. We found no work on $\min\sum\bigl(\frac{|I|^3}{12}+\frac{W(I)^2}{|I|}\bigr)$.

## B. With midpoint cuts the risk oscillates

**Verdict: the phenomenon is known for minimax risk in wavelet models. For the risk at a fixed density, or for histograms, we found nothing earlier.**

* **Donoho and Johnstone (1998)**, as reported by **Cai** ([arXiv:1203.4911](https://arxiv.org/abs/1203.4911), eq. (23)). In the Gaussian sequence model with a dyadic wavelet structure, the minimax Bayes risk over a Besov ball of radius $M$ is
$$\gamma(Mn^{1/2})\,M^{2/(1+2\alpha)}n^{-2\alpha/(1+2\alpha)}(1+o(1)),$$
where $\gamma$ is a continuous, positive, periodic function of $\log_2(Mn^{1/2})$. For some of the balls this is also the minimax risk.
* **What differs.** That is a worst case over a ball, in a Gaussian model. Ours is the risk of the best tree histogram at one density. What we saw does not say that $\gamma$ is not constant. For halving we show this, and that linear densities have no limit.
* Pötzelberger (search summary only) has the same split into a limit and a periodic profile for optimal quantization of self-similar measures.
* Searched without success: oscillation or log-periodicity of the risk of wavelet thresholding, dyadic histograms, tree approximation and $N$-term approximation. The formulas of Hall and Patil (1995) and the exact risk study of Marron et al. (1998) were not open to us and may contain a remark.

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

## To open in full

1. **Donoho and Johnstone (1998)**, *Minimax estimation via wavelet shrinkage*, the section on Besov bodies. For the exact periodic statement in B, and whether $\gamma$ is shown to vary. Must be cited.
2. **Engel (1997)**, *The multiresolution histogram*, Metrika 46, and **Engel (1994)**, J. Multivariate Anal. 49. Dyadic histograms by exact MISE. The most likely place for a constant or a remark on oscillation.
3. **Mohlin (2018)**, Lund working paper 2018:12. To be sure that it has no constant for restricted cuts.
4. **Donoho (1997)**, *CART and best-ortho-basis*. For the exact oracle inequality and any comparison with free cuts.
5. **Pötzelberger**, *The quantization error of self-similar distributions*. Closest in form to A and B.
6. **Marron, Adak, Johnstone, Neumann and Patil (1998)** and **Hall and Patil (1995)**. For oscillation of exact wavelet risks.
7. **Blanchard, Schäfer, Rozenholc and Müller (2007)** and **Klemelä (2009)**. For the leading constants in density estimation with $L^2$ loss.
8. **Fryzlewicz (2007)**. For any numerical comparison of balanced and unbalanced bases.

Also searched, with nothing on constants for trees: Nobel (1996), Lugosi and Nobel (1996), Scott, Freedman and Diaconis, Birgé and Rozenholc, Rozenholc, Mildenberger and Gather, Kanazawa, and optional Pólya trees.
