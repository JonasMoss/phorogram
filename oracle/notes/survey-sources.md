# Sources for the survey

*Citations of other people's results for the [survey](../survey.md), in the order of its eight sections. Written by an AI agent on 1 January 2027. No human has read this.*

## The answer

* **The best bins fixed before the data are classical.** Scott, and Freedman and Diaconis, have equal bins. Kogure has unequal bins, with our constant $C_{\rm fix}=\frac32 6^{-1/3}\approx0.8255$ and our integral $J=\int(f|f'|)^{2/3}$.
* **Hindsight as a yardstick is known, its constant was not found.** Stone, Celisse, Lerasle, and Arlot and Lerasle compare a rule with the least loss for the sample. They do so over lists of polynomial size, and give no limit for that least loss. The constant $C\approx0.220$ over all partitions was not found in this search.
* **The logarithm in the price of a free search is known in order.** See Castellan, Massart, Birgé and Massart, and Sorba. The sharp constants on both sides of the critical price were not found in this search.
* **The constant of the taut string is known for monotone fits**, not for the string.
* **The identity behind the factor four is known for one cut** (Groeneboom, Janson). Its use to correct AIC was not found in this search. For jumps the factor is two, and the correction is in Ninomiya (2005).
* **The weakest spots** are old papers that could not be opened: Freedman and Diaconis (1981), Hall and Hannan (1988), Denby and Mallows (2009), Barron, Birgé and Massart (1999), the CART book, and Devroye and Lugosi (2001, 2004). Do not quote a theorem number from them.

## How to read the tables

**Checked** says how far the source was checked.

| Word | Meaning |
|:--|:--|
| Full text | The cited passage was read in this search. It does not mean that the whole paper or its proofs were read |
| Earlier | The cited passage was read in the full text by an earlier check by an AI agent, named in the line above the table. It was not read again |
| Abstract | Only the abstract was read |
| Cited | Known only through another source, which is named |
| Record | Only the bibliographic record was seen |

**Relation** compares the source with our result: *same*, *special case* (theirs is a case of ours), *partly* (they share a part), or *different*.
The bibliographic data agree with Crossref or arXiv, except where a row says that there is no record. Page numbers of arXiv papers are those of the arXiv file.

## 1. The natural length

Ours: [natural lengths and one formula](../entries/oracle-loss.md#natural-lengths). Earlier checks: [the taut string](../../literature/taut-string.md), [trees and hindsight](../../literature/trees-and-hindsight.md), [fixed bins](../../splines/notes/literature-histograms.md).

| Source | What it proves | Relation | Checked |
|:--|:--|:--|:--|
| Kogure (1987), *Asymptotically optimal cells for a histogram*, Ann. Statist. 15, 1023–1030, [doi](https://doi.org/10.1214/aos/1176350490) | The best local cell width fixed before the data is proportional to $(f/(nf'^2))^{1/3}$ (the minimizer after (3.13), p. 1028) | Same length, for bins fixed before the data. Ours also scales hindsight | Earlier |
| Birgé (1989), *The Grenander estimator: a nonasymptotic approach*, Ann. Statist. 17, 1532–1549, [doi](https://doi.org/10.1214/aos/1176347380) | For $L^1$ loss the best local bin width is $4^{1/3}(f/(nf'^2))^{1/3}$ (p. 1535 and (3.8), p. 1545) | Same length, another loss and factor | Earlier |
| Barrow and Smith (1978), *Asymptotic properties of best $L_2[0,1]$ approximation by splines with variable knots*, Quart. Appl. Math. 36, 293–304, [doi](https://doi.org/10.1090/qam/508773) | The best knots for approximation without noise have a limiting density, which for step functions is proportional to $\lvert f'\rvert^{2/3}$ (section 3, Theorems 2–3) | Same as our density for few bins. No noise | Earlier, in the [reading list](../../literature/README.md#closest-results) |
| Burchard and Hale (1975), *Piecewise polynomial approximation on optimal meshes*, J. Approx. Theory 14, 128–147, [doi](https://doi.org/10.1016/0021-9045%2875%2990084-2) | The sharp limit of the best $L_p$ approximation by $k$ polynomial pieces with free knots. For step functions and $p=2$ the least squared error times $k^2$ tends to $\frac1{12}(\int\lvert f'\rvert^{2/3})^3$, for every absolutely continuous $f$ (Theorem 1.1, p. 129) | Same value as ours for few bins. No noise | Full text, pp. 128–141 |
| Creutzig, Müller-Gronbach and Ritter (2007), *Free-knot spline approximation of stochastic processes*, J. Complexity 23, 867–889, [doi](https://doi.org/10.1016/j.jco.2007.05.003), [arXiv](https://arxiv.org/abs/math/0612313) | The least sup-norm error of a Brownian path by $k$ polynomial pieces, with knots chosen from the path, has a sharp constant, and for $L_p$ with $p<\infty$ there are two bounds (Theorem 2, p. 3) | Different: the path is the target, in our local model it is the noise | Earlier |
| Nussbaum (1996), *Asymptotic equivalence of density estimation and Gaussian white noise*, Ann. Statist. 24, 2399–2430, [doi](https://doi.org/10.1214/aos/1032181160) | A sample of size $n$ from $f$ is asymptotically equivalent, in Le Cam's sense, to observing $\sqrt f$ in white noise of variance $\frac1{4n}$. The class: densities on $[0,1]$ in a Hölder ball of exponent above $\frac12$, bounded below by a positive constant (Theorem 1.1, p. 2400) | Different: background for our Brownian local model. It does not cover our setting. A density in $H^1[0,1]$ need not have a Hölder exponent above $\frac12$, and for Sobolev classes he gets a limit at smoothness 1 (p. 2402). It also compares rules that see only the data, and hindsight sees $f$ too. Our proofs do not use it | Full text, pp. 2399–2403 |

## 2. Nobody picks

Bins fixed before the data. Ours: [the least loss](../entries/oracle-loss.md#1-the-least-loss) and [equal bins](../entries/regular.md). Earlier checks: [fixed bins](../../splines/notes/literature-histograms.md) and [bins and penalties](../../literature/bins-and-penalties.md).

| Source | What it proves | Relation | Checked |
|:--|:--|:--|:--|
| Sturges (1926), *The choice of a class interval*, J. Amer. Statist. Assoc. 21, 65–66, [doi](https://doi.org/10.1080/01621459.1926.10502161) | It proposes a rule for the class width, with no theorem that we need | Different | Record |
| Scott (1979), *On optimal and data-based histograms*, Biometrika 66, 605–610, [doi](https://doi.org/10.1093/biomet/66.3.605) | It derives the width of equal bins that asymptotically minimizes the integrated mean squared error, and a rule for data with the normal density as reference | Same, for the best equal bins. We need only $f\in H^1[0,1]$ | Abstract |
| Freedman and Diaconis (1981), *On the histogram as a density estimator: $L_2$ theory*, Z. Wahrsch. Verw. Gebiete 57, 453–476, [doi](https://doi.org/10.1007/BF01025868) | It treats the mean squared error of equal bins and their best width, and gives conditions for a lower bound on the bias | Same, as far as the citing papers say | Cited by Stone (1984), p. 2, for the bias. No theorem number known to us |
| Kogure (1987), as in section 1 | For $f$ twice continuously differentiable, with $f,f',f''$ square integrable, the least mean loss over all partitions fixed before the data, times $n^{2/3}$, tends to $C_{\rm fix}J$ (Theorem 1, p. 1024). Equal cells inside equal blocks attain it (Proposition 2, p. 1025) | Same. Ours holds for all densities in $H^1[0,1]$ | Earlier. The abstract again now |
| Kogure (1989), in Japanese, on optimal class intervals by mean integrated squared error, Sugaku 41, 237, [J-STAGE](https://www.jstage.jst.go.jp/article/sugaku1947/41/3/41_3_237/_pdf) | It restates the limit with the constant $\frac32 6^{-1/3}$ (Theorem 3, pp. 242–243), and has a rule from the data with the same limit (Theorem 5, p. 244) | Same, as above | Earlier. The site gave an empty reply now |
| Kanazawa (1988), *An optimal variable cell histogram*, Comm. Statist. Theory Methods 17, 1401–1422, [doi](https://doi.org/10.1080/03610928808829688) | For a fixed number of cells, the cuts that maximize a Hellinger criterion on the sample tend to the best cuts for $f$ (pp. 1404–1405) | Different loss. No rate | Earlier. The abstract again now |
| Kanazawa (1992), *An optimal variable cell histogram based on the sample spacings*, Ann. Statist. 20, 291–304, [doi](https://doi.org/10.1214/aos/1176348523) | Among histograms with cuts at order statistics of fixed rank, a number of cells of order $n^{1/3}$ minimizes the mean Hellinger distance, with rate $n^{-2/3}$ and an explicit constant (Theorem 1, p. 296) | Different loss. The cuts depend on the sample, but only through ranks fixed in advance | Earlier. The abstract again now |
| Lecoutre (1985), *The $L_2$-optimal cell width for the histogram*, Statist. Probab. Lett. 3, 303–306, [doi](https://doi.org/10.1016/0167-7152%2885%2990060-4) | By its title, it treats the best cell width in $L_2$ | Probably the same as Scott | Record |
| Terrell and Scott (1985), *Oversmoothed nonparametric density estimates*, J. Amer. Statist. Assoc. 80, 209–214, [doi](https://doi.org/10.1080/01621459.1985.10477163) | Under mild smoothness conditions the best number of equal bins for a density on the line is at least about $(2n)^{1/3}$ | Different: a bound over densities, useful next to Scott's rule | Abstract |
| Li, Guo and Munk (2019), *Multiscale change-point segmentation: beyond step functions*, Electron. J. Stat. 13, 3254–3296, [doi](https://doi.org/10.1214/19-EJS1608), [arXiv](https://arxiv.org/abs/1708.03942) | For $f(x)=x$ with Gaussian noise it gives the constant of the best fixed partition (Example 2, p. 17) | Special case of Kogure's constant. The printed value $(6^{2/3}+6^{-1/3})/12$ seems to be a slip for $\frac{6^{2/3}}{12}+6^{-1/3}\approx0.8255$ | Full text |

*Few bins.* The limit $\frac1{12}I_2^3$ for the loss with few bins is best approximation by step functions. Cite Burchard and Hale, Theorem 1.1, for the value, and Barrow and Smith for the knots (section 1).

## 3. The truth picks

The partition may depend on both $f$ and the sample. Ours: [the least loss](../entries/oracle-loss.md), [freedom](../entries/freedom.md), [greedy cuts](../entries/greedy.md). Earlier checks: [trees and hindsight](../../literature/trees-and-hindsight.md), [trees](split-literature-trees.md), [Kakutani splitting](split-literature-kakutani.md).

| Source | What it proves | Relation | Checked |
|:--|:--|:--|:--|
| Stone (1985), *An asymptotically optimal histogram selection rule*, Proc. Berkeley Conf. in Honor of Jerzy Neyman and Jack Kiefer, vol. II, 513–520. No DOI. Report 34 (1984), [scan](https://digicoll.lib.berkeley.edu/record/85658/files/34.pdf) | For a bounded density on $\mathbb R^d$ and a list of widths and origins that grows at most like a power of $n$, a score computed from the sample picks a histogram whose loss divided by the least loss on the list tends to one almost surely, if the squared bias is not too small (Theorem 1, p. 2) | Partly: the same yardstick, for equal bins. No limit for the least loss | Full text of the report. The pages of the book come from other papers' references |
| Celisse (2014), *Optimal cross-validation in density estimation with the $L^2$-loss*, Ann. Statist. 42, 1879–1910, [doi](https://doi.org/10.1214/14-AOS1240), [arXiv](https://arxiv.org/abs/0811.0802) | For a list of polynomial size and $p/n\to0$, leave-$p$-out has loss over least loss tending to one almost surely (Theorem 3.1, pp. 14–15) | Partly: the same yardstick, a much smaller list | Full text |
| Lerasle (2012), *Optimal model selection in density estimation*, Ann. Inst. Henri Poincaré Probab. Stat. 48, 884–908, [doi](https://doi.org/10.1214/11-AIHP425) | For lists of polynomial size, a resampling penalty has loss at most $1+o(1)$ times the least loss, with high probability (Theorem 3.3 and Corollary 4.1, pp. 890–893) | Partly, as above | Full text |
| Arlot and Lerasle (2016), *Choice of $V$ for $V$-fold cross-validation in least-squares density estimation*, J. Mach. Learn. Res. 17, [JMLR](https://jmlr.org/papers/volume17/14-296/14-296.pdf), [arXiv](https://arxiv.org/abs/1210.5830) | The corrected $V$-fold rule has an oracle inequality with leading constant tending to one (Theorem 5, p. 10) | Partly, as above | Full text |
| Birgé (2008, revised 2013), *Model selection for density estimation with $L_2$-loss*, [arXiv](https://arxiv.org/abs/0808.1416) | For a countable family of partitions with weights, a rule that splits the sample has risk at most a constant times the best bias plus a price for the family ((4.2), p. 17) | Different: all subsets of a grid are allowed (p. 10), but there is no sharp constant | Full text |
| Donoho and Johnstone (1994), *Ideal spatial adaptation by wavelet shrinkage*, Biometrika 81, 425–455, [doi](https://doi.org/10.1093/biomet/81.3.425) | Wavelet shrinkage comes within a factor of order $\log^2n$ of the ideal risk of piecewise polynomials, where the ideal partition knows $f$ but not the noise (p. 428, Theorem 5, pp. 442–443) | Different: that ideal is our bins fixed before the data | Earlier |
| Lugosi and Nobel (1996), *Consistency of data-driven histogram methods for density estimation and classification*, Ann. Statist. 24, 687–706, [doi](https://doi.org/10.1214/aos/1032894460) | Histograms with cells chosen from the sample are consistent in $L^1$ almost surely if the cells shrink, their number is $o(n)$, and the logarithm of the number of possible divisions of the sample is $o(n)$ (Theorem 1) | Different: consistency, no rate | Earlier. The abstract again now |
| Devroye and Lugosi (2001), *Combinatorial methods in density estimation*, Springer, [doi](https://doi.org/10.1007/978-1-4613-0125-7) | It develops a method that picks parameters of density estimates with $L^1$ error within a constant factor of the best possible | Different loss and a constant factor | Cited, from catalogue texts |
| Devroye and Lugosi (2004), *Bin width selection in multivariate histograms by the combinatorial method*, Test 13, 129–145, [doi](https://doi.org/10.1007/bf02603004) | The chosen bin widths are $L^1$-optimal up to a constant factor and an additive term | Different, as above | Cited, from search summaries. The author's site was refused |
| Chan, Diakonikolas, Servedio and Sun (2014), *Near-optimal density estimation in near-linear time using variable-width histograms*, [arXiv](https://arxiv.org/abs/1411.0169) | A sample of size $k/\varepsilon^2$, up to logarithms, gives a histogram with $O(k\log^2(1/\varepsilon))$ pieces and total variation error at most a constant times that of the best with $k$ pieces, plus $\varepsilon$, with probability $\frac9{10}$ (Theorem 1) | Different loss. No sharp constant | Full text |
| Xu and Raginsky (2017), *Information-theoretic analysis of generalization capability of learning algorithms*, [arXiv](https://arxiv.org/abs/1705.07809) | A choice that carries $I$ nats about noise of size $\sigma$ gains at most $\sigma\sqrt{2I}$ (Lemma 1, p. 3) | The tool behind our threshold for nats | Earlier |
| Cohen and Mirebeau (2009), *Adaptive and anisotropic piecewise polynomial approximation*, in *Multiscale, Nonlinear and Adaptive Approximation*, Springer, [arXiv](https://arxiv.org/abs/1101.1587) | A dyadic partition with $N$ cells takes $2N$ bits (p. 7), and without noise halving has the same order of sup-norm error as free cuts (Theorems 2.2 and 2.3) | Partly: the count of bits. No noise and no sharp constant | Earlier |
| Birman and Solomyak (1967), *Piecewise-polynomial approximations of functions of the classes $W_p^\alpha$*, Math. USSR-Sb. 2, 295–317, [doi](https://doi.org/10.1070/sm1967v002n03abeh002343) | Splitting cubes into halves where the function varies most gives, with $N$ cells, the order of error $N^{-\alpha/m}$ in $m$ dimensions (Theorems 2.1, 3.1 and 3.2, pp. 299 and 305). For step functions on an interval and $f'\in L^p$, $p>1$, that is $N^{-1}$ in the sup norm | Partly: halving has the right order without noise. No sharp constant | Full text, pp. 295–308 |
| Cohen, Dahmen, Daubechies and DeVore (2001), *Tree approximation and optimal encoding*, Appl. Comput. Harmon. Anal. 11, 192–226, [doi](https://doi.org/10.1006/acha.2001.0336) | Wavelet approximation with the kept terms on a tree has the same order as free choice of the terms, over Besov balls above the critical line (Theorem 4.1 and Corollary 4.2, pp. 207–209). The places of a tree cost a number of bits proportional to its size (Lemma 6.1, p. 211) | Partly: orders only, no noise | Full text, pp. 192–212 |
| Keßeböhmer and Niemann (2026), *Lower partition entropies and generalised adaptive approximations*, [arXiv](https://arxiv.org/abs/2612.20693) | The number of cells of an adaptive partition without noise converges or oscillates, and halving with uniform mass oscillates (Example 3.13, pp. 15–16) | Partly: the same two cases, without noise | Earlier |
| Janson and Neininger (2008), *The size of random fragmentation trees*, [arXiv](https://arxiv.org/abs/math/0609350) | The mean size of a fragmentation tree oscillates if all pieces are powers of one number (Example 8.1) | Partly, as above | Earlier |
| Nobel (1997), *Recursive partitioning to reduce distortion*, IEEE Trans. Inform. Theory 43, 1122–1133, [doi](https://doi.org/10.1109/18.605573) | Greedy splitting under a known distribution has distortion tending to zero (Theorem 2) | Different: no noise, no rate | Earlier, in the author's manuscript |
| Mazumder and Wang (2023), *On the convergence of CART under sufficient impurity decrease condition*, [arXiv](https://arxiv.org/abs/2310.17114) | CART of a chosen depth has rate $n^{-2/3}$ up to logarithms for a linear regression function (Theorem 2.3, p. 6, and Example 2.1, p. 7) | Partly: the splits are fitted, and a logarithm stays | Earlier |

**Kakutani splitting** (splitting the longest cell) concerns where the cuts end up, not a loss.

| Source | What it proves | Relation | Checked |
|:--|:--|:--|:--|
| Kakutani (1976), *A problem of equidistribution on the unit interval $[0,1]$*, Lecture Notes in Math. 541, 369–375, [doi](https://doi.org/10.1007/bfb0081068) | If each longest cell is split in the ratio $\alpha:1-\alpha$, the cuts become uniformly distributed, for every $\alpha\in(0,1)$ | Different: no loss and no data | Cited by Volčič, Theorem 1.3. An earlier check had the paper itself, but gives no page |
| Volčič (2009), *A generalization of Kakutani's splitting procedure*, [arXiv](https://arxiv.org/abs/0901.3235) | Repeated splitting of the longest cells by any fixed finite pattern gives uniformly distributed partitions, starting from $[0,1]$ (Theorem 2.7). From another start this can fail (Remark 2.2, p. 4) | Different, as above | Full text for the theorems, earlier for the remark |
| Aistleitner and Hofer (2013), *Uniform distribution of generalized Kakutani's sequences of partitions*, Ann. Mat. Pura Appl. 192, 529–538, [doi](https://doi.org/10.1007/s10231-011-0235-9) | It says exactly for which starting partitions the cuts become uniformly distributed (Theorem 2.1, p. 532) | The halving case agrees with our direct argument | Earlier |
| van Zwet (1978), *A proof of Kakutani's conjecture on random subdivision of longest intervals*, Ann. Probab. 6, 133–137, [doi](https://doi.org/10.1214/aop/1176995617) | If the longest interval is cut at a uniform random point, the cuts become uniformly distributed with probability one (the only theorem, p. 133) | Different, as above | Full text, whole |

## 4. A pilot picks

Ours: [matching the oracle from the sample](../entries/attainment.md). Earlier check: [trees and hindsight](../../literature/trees-and-hindsight.md).

| Source | What it proves | Relation | Checked |
|:--|:--|:--|:--|
| Kon and Plaskota (2005), *Information-based nonlinear approximation: an average case setting*, J. Complexity 21, 211–229, [doi](https://doi.org/10.1016/j.jco.2004.11.001) | For a random function with a known prior, the best approximation of the posterior centre has at most 4 times the least possible error (Corollary 1, p. 218). For a Gaussian prior and a Hilbert norm nothing does better (Remark 3, pp. 218–219) | Partly: the same plan, estimate first and then approximate. There the prior is known and the yardstick is another | Earlier |
| Rudemo (1982), *Empirical choice of histograms and kernel density estimators*, Scand. J. Statist. 9, 65–78. No record in Crossref | It defines least-squares cross-validation for histograms and kernels ((2.8) and (3.4), pp. 68–69). It has no optimality theorem | The score that picks our pilot | Earlier |
| Bowman (1984), *An alternative method of cross-validation for the smoothing of density estimates*, Biometrika 71, 353–360, [doi](https://doi.org/10.1093/biomet/71.2.353) | By citing papers, it proposes the same score for kernels | As above | Record |
| Kogure (1989), Theorem 5, as in section 2 | Bins computed from the sample reach the limit $C_{\rm fix}J$ of the best fixed bins | Different: it reaches the best fixed bins, we reach hindsight | Earlier |
| Donoho (1997), *CART and best-ortho-basis: a connection*, Ann. Statist. 25, 1870–1911, [doi](https://doi.org/10.1214/aos/1069362377) | Dyadic CART comes within a factor of order $\log N$ of its ideal risk (Theorem 7.2, p. 1885) | Different: a logarithmic factor, and an ideal that does not see the noise | Earlier. The abstract again now |
| Chatterjee and Goswami (2021), *Adaptive estimation of multivariate piecewise polynomials and bounded variation functions by optimal decision trees*, Ann. Statist. 49, 2531–2551, [doi](https://doi.org/10.1214/20-AOS2045), [arXiv](https://arxiv.org/abs/1911.11562) | The best tree with a price of order $\log N$ per piece has risk within a factor $\frac{1+\delta}{1-\delta}$ of the best bias plus that price (Theorem 2.1, p. 12) | Different: the factor is near one, but the price has a logarithm | Earlier |

## 5. The fit picks

### Width, price and number

Ours: [width and price](../entries/width-and-price.md) and [the number of bins](../entries/bin-number.md). Earlier check: [bins and penalties](../../literature/bins-and-penalties.md).

| Source | What it proves | Relation | Checked |
|:--|:--|:--|:--|
| Castellan (2000), *Sélection d'histogrammes à l'aide d'un critère de type Akaike*, C. R. Acad. Sci. Paris Sér. I 330, 729–732, [doi](https://doi.org/10.1016/S0764-4442%2800%2900250-0), and (2003), *Density estimation via exponential model selection*, IEEE Trans. Inform. Theory 49, 2052–2060, [doi](https://doi.org/10.1109/TIT.2003.814485) | For all coarsenings of a grid with $N$ cells, a likelihood price of order $\log\frac ND$ per bin is enough for Hellinger risk (2000, Theorem 2.1 and p. 732, and 2003, p. 2055) | Partly: the order of the price. Another loss and no sharp constant | Earlier. Of 2003 the abstract again now |
| Massart (2000), *Some applications of concentration inequalities to statistics*, Ann. Fac. Sci. Toulouse 9, 245–303, [Numdam](https://www.numdam.org/item?id=AFST_2000_6_9_2_245_0) | The same bound, and the statement that the logarithm is necessary in the minimax sense (section 3.3, case of irregular histograms) | As above | Full text |
| Massart (2007), *Concentration inequalities and model selection*, Lecture Notes in Math. 1896, [doi](https://doi.org/10.1007/978-3-540-48503-2) | For one partition per dimension, a likelihood penalty $cD/n$ works if $c>\frac12$ (Theorem 7.9, p. 232), and fails for uniform $f$ if $c<\frac12$ (Theorem 7.10, p. 238) | Different: few partitions, so no logarithm | Earlier. The second statement is also Theorem 3.3 of Massart (2000), read now |
| Birgé and Massart (2007), *Minimal penalties for Gaussian model selection*, Probab. Theory Related Fields 138, 33–73, [doi](https://doi.org/10.1007/s00440-006-0011-8) | For choosing among all subsets of $N$ variables the borderline penalty is $D(1+2\log\frac ND)$ (Proposition 2 and (34), pp. 45–47) | Partly: the same price as ours to first order, for another problem. For partitions they have it only as sufficient | Earlier |
| Sorba (2017), *Pénalités minimales pour la sélection de modèle*, thesis, [HAL](https://theses.hal.science/tel-01515957) | For all partitions of a grid and Gaussian noise, a price below $q\cdot2\log\frac Nk$ with $q<\frac12$ makes the loss too large, for any signal (Proposition 8.7, p. 54) | Same lower threshold, in regression. The constants on both sides of the upper one are not there | Earlier |
| Barron, Birgé and Massart (1999), *Risk bounds for model selection via penalization*, Probab. Theory Related Fields 113, 301–413, [doi](https://doi.org/10.1007/s004400050210) | It gives risk bounds for penalized estimators over general lists of models | Different: no sharp constants, as far as we know | Cited by Birgé and Rozenholc (2006) and by Rozenholc, Mildenberger and Gather (2010) |
| Rozenholc, Mildenberger and Gather (2010), *Combining regular and irregular histograms by penalized likelihood*, Comput. Statist. Data Anal. 54, 3313–3323, [doi](https://doi.org/10.1016/j.csda.2010.04.021) | It proposes the penalty $\log\binom{n-1}{D-1}+D-1+\log^{2.5}D$ for cuts at observations, and lets equal and unequal bins compete. In simulations its squared Hellinger risk is at most about twice that of the best other method | Different: a method with simulations, no theorem. We analyse this penalty for one density | Full text of the preprint (HAL hal-00712352), (5) and (6), pp. 1–11 |
| Boysen, Kempe, Liebscher, Munk and Wittich (2009), *Consistencies and rates of convergence of jump-penalized least squares estimators*, Ann. Statist. 37, 157–183, [doi](https://doi.org/10.1214/07-AOS558), [arXiv](https://arxiv.org/abs/0902.4838) | In regression, least squares with a price per jump has $L^2$ error of order $(\log n/n)^{1/3}$ for functions of bounded variation (Theorem 2 and Example 1, p. 8) | Partly: the rate, without the constant | Full text |
| Gao, Han and Zhang (2017), *On estimation of isotonic piecewise constant signals*, [arXiv](https://arxiv.org/abs/1705.06386) | For signals with $k\ge3$ pieces the minimax loss is of order $\sigma^2k\log(en/k)$ (Theorem 4.1, p. 10) | Different: a worst case. It explains the logarithm | Earlier |
| Rissanen, Speed and Yu (1992), *Density estimation by stochastic complexity*, IEEE Trans. Inform. Theory 38, 315–323, [doi](https://doi.org/10.1109/18.119689) | It chooses the number and the places of unequal bins by the shortest code length, with dynamic programming, for cuts on a grid (section II, pp. 316–318). Nothing is proved about these bins beyond a code at most about 3 bits longer than with equal bins. The theorems are about equal bins whose number grows like $n^{1/3}$: the extra code per observation is at most of order $n^{-2/3}$, and no code does better for most densities (Theorems 1 and 2, p. 319) | Different: code length, no squared error | Full text, pp. 315–320 |
| Li, Munk, Sieling and Walther (2020), *The essential histogram*, Biometrika 107, 347–364, [doi](https://doi.org/10.1093/biomet/asz081), [arXiv](https://arxiv.org/abs/1612.07216) | The histogram with the fewest bins in a multiscale confidence set has, for a step density, too many bins with probability at most $\alpha$, and finds the right number in the limit (Theorem 6) | Different: a guarantee on the number of bins, none on squared error | Full text |
| Denby and Mallows (2009), *Variations on the histogram*, J. Comput. Graph. Statist. 18, 21–31, [doi](https://doi.org/10.1198/jcgs.2009.0002) | It proposes a compromise between bins of equal width and bins of equal area, and says that the asymptotics of mean squared error lead to poor advice for looking at data | Different: no theorem that we need, but an objection to our yardstick that the survey should name | Abstract |
| Davies, Gather, Nordman and Weinert (2009), *A comparison of automatic histogram constructions*, ESAIM Probab. Stat. 13, 181–196, [doi](https://doi.org/10.1051/ps:2008005) | In simulations the taut string is best for almost all test densities, in Hellinger distance and in finding peaks. No rule for equal bins is best everywhere (pp. 194–196) | Different: simulations, other criteria | Full text |
| Simensen, Christensen and Hjort (2026), *Random irregular histograms*, Comput. Statist. Data Anal., [doi](https://doi.org/10.1016/j.csda.2026.108367), [arXiv](https://arxiv.org/abs/2505.22034) | A Bayesian irregular histogram has Hellinger error of order $(n/\log n)^{-\alpha/(2\alpha+1)}$ for positive $\alpha$-Hölder densities, $\alpha\le1$ (Theorem 2) | Different loss. A rate with a logarithm | Full text |

### The correction of AIC

| Source | What it proves | Relation | Checked |
|:--|:--|:--|:--|
| Groeneboom (2011), *Vertices of the least concave majorant of Brownian motion with parabolic drift*, Electron. J. Probab. 16, [doi](https://doi.org/10.1214/EJP.v16-959), [arXiv](https://arxiv.org/abs/1011.0028), and Janson (2012), *Moments of the location of the maximum of Brownian motion with parabolic drift*, [arXiv](https://arxiv.org/abs/1209.3867) | If $W(t)-\gamma t^2$ has its maximum $M$ at $V$, then $\mathbb E\gamma V^2=\frac13\mathbb EM$ (Groeneboom, Lemma 2.4, and Janson, (1.7) and (1.8), p. 2) | The identity behind our factor four | Earlier. Crossref has pages 2334–2358 for Groeneboom, the arXiv record 2234–2258 |
| Ye (1998), *On measuring and correcting the effects of data mining and model selection*, J. Amer. Statist. Assoc. 93, 120–131, [doi](https://doi.org/10.1080/01621459.1998.10474094), and Efron (2004), *The estimation of prediction error*, J. Amer. Statist. Assoc. 99, 619–632, [doi](https://doi.org/10.1198/016214504000000692) | For Gaussian noise the gap between training error and loss is $2\sum_i\operatorname{cov}(\hat\mu_i,y_i)$ for any procedure (Ye, Theorem 1, p. 123, Efron, (2.8)). Both estimate it from the data | Partly: the same gap in general. We did not find a constant for cuts on a slope | Full text, Ye pp. 120–130, Efron pp. 619–621 |
| Ninomiya (2005), *Information criterion for Gaussian change-point model*, Statist. Probab. Lett. 72, 237–247, [doi](https://doi.org/10.1016/j.spl.2004.10.037) | For jumps of fixed size the gap is extra loss plus training gain (Theorem 1, pp. 241–242). With a Brownian approximation each is $\frac32$, so a jump costs 6 in AIC (p. 243) | Same split as ours, for jumps, where the factor is two. No slopes | Full text, whole |
| Ninomiya (2015), *Change-point model selection via AIC*, Ann. Inst. Statist. Math. 67, 943–961, [doi](https://doi.org/10.1007/s10463-014-0481-x), and Nakajima and Ninomiya (2025), *Akaike information criterion for segmented regression models*, [arXiv](https://arxiv.org/abs/2506.08760) | A jump costs 6 in AIC and another parameter 2, if the jumps tend to zero slowly (2025, Theorem 5, p. 15). For jumps of fixed size the cost depends on the law of the data (Theorem 4) | Different: jumps, where we have slopes | Abstract, and earlier |
| Arlot (2009), *Model selection by resampling penalization*, Electron. J. Stat. 3, 557–624, [doi](https://doi.org/10.1214/08-EJS196), [arXiv](https://arxiv.org/abs/0906.3124) | It calls the gap for the actual sample the ideal penalty, and has oracle inequalities for histograms in regression | Partly: the same yardstick. No search over cuts | Earlier |

### Trees

Ours: [fitted trees](../entries/fitted-trees.md). Earlier checks: [trees](split-literature-trees.md), [trees and hindsight](../../literature/trees-and-hindsight.md), [CART and width](cart-width-literature.md).

| Source | What it proves | Relation | Checked |
|:--|:--|:--|:--|
| Breiman, Friedman, Olshen and Stone (1984), *Classification and regression trees*, Wadsworth, [doi of the 2017 reprint](https://doi.org/10.1201/9781315139470) | It defines CART and pruning by a price per leaf, and proves that greedy cuts on pure noise prefer the ends (Theorem 11.1) | The method we study. Our risk theorems are different | Cited by Ishwaran (2015), Theorem 4 |
| Donoho (1997), as in section 4 | The best pruning of the full dyadic tree can be computed fast, and comes within a logarithmic factor of its ideal risk | Different: no sharp constant | Earlier. The abstract again now |
| Engel (1994), *A simple wavelet approach to nonparametric regression from recursive partitioning schemes*, J. Multivariate Anal. 49, 242–254, [doi](https://doi.org/10.1006/jmva.1994.1024), and (1997), *The multiresolution histogram*, Metrika 46, 41–57, [doi](https://doi.org/10.1007/bf02717165) | It proposes to keep a halving if it, or any halving below it, has a standardized gain above 2 | Different. Our note has a short proof that his rule is not consistent at his finest recommended resolution ([section F](split-literature-trees.md#f-what-the-methods-do)) | Earlier, both papers |
| Kolaczyk and Nowak (2004), *Multiscale likelihood analysis and complexity penalized estimation*, Ann. Statist. 32, 500–527, [doi](https://doi.org/10.1214/009053604000000076), [arXiv](https://arxiv.org/abs/math/0406424) | Penalized trees have near-optimal Hellinger rates, with one logarithm more for midpoint cuts than for free cuts (Theorem 4) | Different: rates and another loss | Earlier |
| Ram and Gray (2011), *Density estimation trees*, KDD, 627–635, [doi](https://doi.org/10.1145/2020408.2020507) | It defines CART for densities with squared error, pruned by cross-validation | The method we study | Earlier |
| Cattaneo, Klusowski and Tian (2022), *On the pointwise behavior of recursive partitioning and its implications for heterogeneous causal effect estimation*, [arXiv](https://arxiv.org/abs/2211.10805) | For constant $f$ the first cut of CART is near an end with probability bounded below (Theorem 4.1, p. 8), and the error at a point has a factor $\sqrt{\log\log n}$ (Theorem 4.2, p. 9) | Partly: the source of our iterated logarithm. Ours is for integrated loss and all prunings | Earlier |
| Xu, Cai and Tan (2026), *On stopping rules and spatial adaptation for CART*, [arXiv](https://arxiv.org/abs/2608.15649) | For $f(x)=\sqrt x$ no single least leaf size is right at both ends (Theorem 6.1, p. 17), and end cuts persist where $f$ varies less than the noise (Theorem 7.2, p. 19) | Partly, as above | Earlier |

### The taut string and monotone fits

Ours: [the taut string](../entries/taut-string.md). Earlier check: [the taut string](../../literature/taut-string.md).

| Source | What it proves | Relation | Checked |
|:--|:--|:--|:--|
| Davies and Kovac (2001), *Local extremes, runs, strings and multiresolution*, Ann. Statist. 29, 1–65, [doi](https://doi.org/10.1214/aos/996986501) | It introduces the string and runs for regression with few local extremes | Different: no risk constant in the abstract | Abstract |
| Davies and Kovac (2004), *Densities, spectral densities and modality*, Ann. Statist. 32, 1093–1136, [doi](https://doi.org/10.1214/009053604000000364), [arXiv](https://arxiv.org/abs/math/0410071) | The string has the fewest modes in a tube around the empirical distribution function (Theorem 3.1). In a tube of radius $C/\sqrt n$ it finds the right number and places of the modes, for large $C$ (Theorem 4.1), and away from them its error at a point is of order $\lvert f'(t)\rvert^{1/3}(\log n/n)^{1/3}$ (Theorem 4.2 (d)) | Different: modes, and error at points with a logarithm. We have the limit of the squared-error risk | Full text |
| Durot (2007), *On the $\mathbb L_p$-error of monotonicity constrained estimators*, Ann. Statist. 35, 1080–1104, [doi](https://doi.org/10.1214/009053606000001497), [arXiv](https://arxiv.org/abs/0708.2219), and Kulikov and Lopuhaä (2005), *Asymptotic normality of the $L_k$-error of the Grenander estimator*, Ann. Statist. 33, 2228–2255, [doi](https://doi.org/10.1214/009053605000000462), [arXiv](https://arxiv.org/abs/math/0602244) | For a smooth strictly monotone density, the loss of the Grenander estimator times $n^{2/3}$ tends in probability to $GJ$ with $G\approx0.664$ (Durot, Theorems 2 and 6 with $p=2$, and Kulikov and Lopuhaä, Theorem 1.1 with $k=2$) | Same constant, for monotone $f$ and another estimator | Earlier |
| Groeneboom (1985), *Estimating a monotone density*, Berkeley conference in honor of Neyman and Kiefer, vol. 2, 539–555, no DOI found, and Groeneboom, Hooghiemstra and Lopuhaä (1999), *Asymptotic normality of the $L_1$ error of the Grenander estimator*, Ann. Statist. 27, 1316–1347, [doi](https://doi.org/10.1214/aos/1017938928) | The $L^1$ loss of the Grenander estimator, times $n^{1/3}$, is asymptotically normal around $0.82\int\lvert\frac12ff'\rvert^{1/3}$ (1985, Theorem 3.1, sketch of proof, and 1999, Theorem 1.1, p. 1317, with proof) | Different loss, same kind of constant | Full text. The first as the CWI report of 1984 |
| Durot (2002), *Sharp asymptotics for isotonic regression*, Probab. Theory Related Fields 122, 222–240, [doi](https://doi.org/10.1007/s004400100171) | The same for isotonic regression and in white noise (Theorems 2 and 3, pp. 225–226) | Different loss | Full text |
| Groeneboom and Wellner (2001), *Computing Chernoff's distribution*, J. Comput. Graph. Statist. 10, 388–400, [doi](https://doi.org/10.1198/10618600152627997) | $\mathbb EZ^2\approx0.26355964$ (Table 4, p. 399), so $G\approx0.66413$ | Same number. Ours has certified bounds | Full text |
| Shashiashvili (2020), *Nonasymptotic bounds for the quadratic risk of the Grenander estimator*, Proc. Roy. Soc. Edinburgh A, [doi](https://doi.org/10.1017/prm.2020.27) | $\mathbb E\int(\hat f-f)^2x\,dx\le2n^{-1/2}$ for every nonincreasing density on $[0,1]$ (Theorem 1.2). The abstract leaves out the weight $x$ | Different loss. [No contradiction](../../literature/taut-string.md#the-weighted-bound-of-shashiashvili) | Full text, whole |
| Meyer and Woodroofe (2000), *On the degrees of freedom in shape-restricted regression*, Ann. Statist. 28, 1083–1104, [doi](https://doi.org/10.1214/aos/1015956708) | In increasing regression with normal errors the mean loss has this limit (Theorem 2, p. 1090), and the number of levels is twice the risk in units of the noise (Corollary 4) | Same constant and count, in regression | Earlier |
| Birgé (1997), *Estimation of unimodal densities without smoothness assumptions*, Ann. Statist. 25, 970–981, [doi](https://doi.org/10.1214/aos/1069362733) | In $L^1$, not knowing the mode costs at most $6n^{-1/2}$ (Corollary 1, p. 975) | Partly: a close relative of the string with one mode, another loss | Earlier |
| Lifshits and Setterqvist (2015), *Energy of taut strings accompanying Wiener process*, Stochastic Process. Appl. 125, 401–427, [arXiv](https://arxiv.org/abs/1405.1651) | The string in a tube of radius $r$ around a Brownian path has mean squared slope of order $r^{-2}$ with a limiting constant (Theorems 1.1 and 1.2) | The flat stretches of our string | Earlier |

## 6. Picking among few

### Equal bins

Ours: [equal bins, AIC and hindsight](../survey.md#equal-bins-aic-and-hindsight) and [equal bins](../entries/regular.md). Earlier check: [bins and penalties](../../literature/bins-and-penalties.md#equal-bins).

| Source | What it proves | Relation | Checked |
|:--|:--|:--|:--|
| Birgé and Rozenholc (2006), *How many bins should be put in a regular histogram*, ESAIM Probab. Stat. 10, 24–45, [doi](https://doi.org/10.1051/ps:2006001) | With $D$ fixed bins the squared Hellinger risk is at most the bias plus $\frac{D-1}{2n}$, and equals the bias plus $\frac{D-1}{8n}(1+o(1))$ if all bins fill up (Theorem 1, p. 29). It proposes the penalty $D-1+(\log D)^{2.5}$ for $D\le n/\log n$, tuned by simulation ((1.1) and (1.2), p. 26) | Different: another loss. The penalty has no optimality theorem | Full text |
| Hall (1990), *Akaike's information criterion and Kullback-Leibler loss for histogram density estimation*, Probab. Theory Related Fields 85, 449–467, [doi](https://doi.org/10.1007/BF01203164) | AIC and the likelihood loss both equal the bias plus $\frac m{2n}$, up to smaller terms, uniformly for $n^\varepsilon\le m\le n^{1-\varepsilon}$ (Theorems 2.1, 2.2 and 3.1, pp. 454–457) | Same at first order. Ours is the second order | Earlier |
| Saumard and Navarro (2018), *Finite sample improvement of Akaike's information criterion*, [arXiv](https://arxiv.org/abs/1803.02078) | AIC with a slightly raised penalty has likelihood loss at most $1+O((\log n)^{-1/2})$ times the least, with high probability (Theorem 3.2, p. 14) | Same at first order | Full text |
| Stone (1985), Celisse (2014), Lerasle (2012), Arlot and Lerasle (2016), as in section 3 | Cross-validation matches hindsight to first order | Same at first order, under various conditions | As in section 3 |
| Arlot and Lerasle (2016), Theorem 6 | Differences of the score have the same variance, up to smaller terms, for leave-one-out and for the exact expected penalty | Partly: why an exact correction does not help. The step to the loss is a heuristic there | Full text |
| Hall and Hannan (1988), *On stochastic complexity and nonparametric density estimation*, Biometrika 75, 705–714, [doi](https://doi.org/10.1093/biomet/75.4.705) | It has an exact formula for the code length of a histogram under a uniform prior. The width that it picks is almost best for the sup norm, and a little too wide for $L_r$ with $r$ finite | Different score. It gives fewer bins than AIC | Abstract. The order $(n/\log n)^{1/3}$ is cited by Simensen et al., pp. 10–11 |
| Yu and Speed (1992), *Data compression and histograms*, Probab. Theory Related Fields 92, 195–229, [doi](https://doi.org/10.1007/bf01194921) | For smooth positive nonuniform densities, the shortest code picks $(3c_fn/\log n)^{1/3}(1+o(1))$ equal bins, which also minimizes the expected redundancy to first order (Theorem 2.4, p. 201, for $f$ bounded, bounded away from zero, with bounded derivative). For uniform $f$ it picks one bin from some $n$ on (Theorem 2.5, p. 204) | Different score, as above | Full text, pp. 197–206 |
| Taylor (1987), *Akaike's information criterion and the histogram*, Biometrika 74, 636–639, [doi](https://doi.org/10.1093/biomet/74.3.636) | It derives the width that AIC picks by a heuristic expansion (p. 637) | Same width | Earlier |
| Kanazawa (1993), *Hellinger distance and Akaike's information criterion for the histogram*, Statist. Probab. Lett. 17, 293–298, [doi](https://doi.org/10.1016/0167-7152%2893%2990205-W) | The best width of equal bins for Hellinger distance equals the AIC width to first order (Theorem 1) | Different loss | Earlier |
| Burman (1985), *A data dependent approach to density estimation*, Z. Wahrsch. Verw. Gebiete 69, 609–628, [doi](https://doi.org/10.1007/BF00532670), and Chow, Geman and Wu (1983), *Consistent cross-validated density estimation*, Ann. Statist. 11, 25–38, [doi](https://doi.org/10.1214/aos/1176346053) | Nothing can be stated before they are read | Possibly the same at first order | Record |
| Wand (1997), *Data-based choice of histogram bin width*, Amer. Statist. 51, 59–64, [doi](https://doi.org/10.1080/00031305.1997.10473591) | It extends Scott's rule to widths from estimates of $\int f'^2$ (section 3) | Different: a plug-in rule | Earlier, in the [reading list](../../literature/README.md#supporting-papers) |
| Hall and Marron (1987), *Extent to which least-squares cross-validation minimises integrated square error in nonparametric density estimation*, Probab. Theory Related Fields 74, 567–581, [doi](https://doi.org/10.1007/BF00363516) | For kernels, the losses of cross-validation and of the best fixed bandwidth exceed the least loss by order $\frac1n$, with limit laws (Theorems 2.1 and 2.2, pp. 570–571) | Same question for kernels. Other order and other answer | Earlier |
| Hall and Johnstone (1992), *Empirical functionals and efficient smoothing parameter selection*, J. R. Stat. Soc. Ser. B 54, 475–509, [doi](https://doi.org/10.1111/j.2517-6161.1992.tb01892.x) | For kernels it has the least that a rule must lose against hindsight, and rules that attain it (pp. 482–493, Theorem 3, p. 492) | As above | Earlier |

### A fixed number of bins

Ours: [a fixed number of bins](../entries/fixed-bins.md), with a comparison [passage by passage](../note/fixed-bin/README.md#earlier-work).

| Source | What it proves | Relation | Checked |
|:--|:--|:--|:--|
| Moss (2015), thesis, University of Oslo, [archive](https://nva.sikt.no/registration/019c947b1f39-1b9166fd-c155-4d6f-b315-221bc643c164) | The fitted cuts and heights have a joint cube-root limit law (Theorems 4.5.6 and 4.5.17), and the correction of AIC is of order $n^{-2/3}$ (Proposition 4.9.2, p. 131) | Same law, under two extra bounds | Earlier |
| Kim and Pollard (1990), *Cube root asymptotics*, Ann. Statist. 18, 191–219, [doi](https://doi.org/10.1214/aos/1176347498) | If an estimator nearly maximizes an empirical mean whose expectation is twice differentiable at a unique interior maximum, and the noise around it grows like the square root of the distance, then $n^{1/3}(\hat\theta-\theta)$ tends to the place where a Gaussian process with parabolic drift is largest (Theorem 1.1, p. 192, conditions (i)–(vii)). That place is unique by Lemma 2.6, p. 197. The Grenander estimator at a point is Example 6.5, pp. 216–217 | The general theory | Full text, pp. 191–198 and 216–217 |
| Banerjee and McKeague (2007), *Confidence sets for split points in decision trees*, Ann. Statist. 35, 543–574, [doi](https://doi.org/10.1214/009053606000001415), [arXiv](https://arxiv.org/abs/0708.1820) | In regression a fitted split and both heights move together at rate $n^{-1/3}$ (Theorem 2.1, pp. 4–5) | Special case in form: one cut, in regression | Earlier |
| Bühlmann and Yu (2002), *Analyzing bagging*, Ann. Statist. 30, 927–961, [doi](https://doi.org/10.1214/aos/1031689014) | It has a cube-root law for a stump (Theorem 3.1, p. 940), whose drift Banerjee and McKeague correct | As above. Cite the correction with it | Earlier |

## 7. What the best histogram looks like

Ours: [the best partition](../entries/best-partition.md). Earlier check: [bin counts](../../literature/irregular-count/README.md). Nothing on the number of bins, their contents or their fluctuations for the best partition in hindsight was found in this search.

| Source | What it proves | Relation | Checked |
|:--|:--|:--|:--|
| Celisse (2014), Lerasle (2012), Arlot and Lerasle (2016), as in section 3 | They define the same best histogram, over smaller lists, and study its loss | Different question: they do not describe it | As in section 3 |
| Kanazawa (1992), as in section 2 | A number of cells of order $n^{1/3}$ minimizes the mean Hellinger distance | Different: for hindsight and squared error the order is $n^{2/3}$ | Earlier |
| Boysen, Liebscher, Munk and Wittich (2007), *Scale space consistency of piecewise constant least squares estimators: another look at the regressogram*, IMS Lecture Notes 55, 65–84, [doi](https://doi.org/10.1214/074921707000000274), [arXiv](https://arxiv.org/abs/math/0609347), and Boysen et al. (2009), as in section 5 | Least squares with a price per jump finds the right number of jumps in the end if $f$ is a step function | Different: step functions, and a fit that does not see $f$ | Earlier |
| Dunlap (2015), *Expected regularized total variation of Brownian motion*, [arXiv](https://arxiv.org/abs/1511.03633) | It has the exact mean of the largest $\sum\lvert\Delta W\rvert$ over cuts of a Brownian path, at a price per cut (Theorem 1) | A relative that is solved, with another cost | Earlier |
| Aldous and Pitman (2004), *Two recursive decompositions of Brownian bridge*, [arXiv](https://arxiv.org/abs/math/0402399) | It uses the known coding of a random map by the returns of a walk (p. 6) | The picture behind our bins as trees, for the uniform density | Earlier |
| Dwass (1959, [doi](https://doi.org/10.1214/aoms/1177706085), and 1961, [doi](https://doi.org/10.2140/pjm.1961.11.127)) | They study how often an empirical distribution function meets a line | May contain our law for the uniform density | Record |

## 8. Where the picture ends

| Source | What it proves | Relation | Checked |
|:--|:--|:--|:--|
| Li, Guo and Munk (2019), as in section 2 | The multiscale segmentation has loss within a factor of order $\log n$ of the best partition fixed before the data (Theorem 4, p. 17) | Different: fixed benchmark and a logarithm | Full text |
| van Eeden (1985), *Mean integrated squared error of kernel estimators when the density and its derivative are not necessarily continuous*, Ann. Inst. Statist. Math. 37, 461–472, [doi](https://doi.org/10.1007/bf02481114), and Cline and Hart (1991), *Kernel estimation of densities with discontinuities or discontinuous derivatives*, Statistics 22, 69–84, [doi](https://doi.org/10.1080/02331889108802286) | Cline and Hart give the mean squared error of kernel estimates when a derivative of the density, or the density, has jumps. With more continuous derivatives the rate improves | Candidates to cite for the order $n^{-1/2}$ of kernel pilots at jumps, once read | Cline and Hart: abstract. Van Eeden: record |
| Yao (1988), *Estimating the number of change-points via Schwarz' criterion*, Statist. Probab. Lett. 6, 181–189, [doi](https://doi.org/10.1016/0167-7152%2888%2990118-6) | By its title, it treats the number of jumps of a step function by the Schwarz criterion | Different: step functions, which our limits leave out | Record |
| Gao, Han and Zhang (2017), as in section 5 | For monotone signals with $k\ge2$ pieces the minimax loss is of order $\sigma^2k\log\log(16n/k)$ (p. 2) | Different: a worst case for flat pieces. It explains the iterated logarithm | Earlier |
| Birgé (1987), *Estimating a density under order restrictions: nonasymptotic minimax risk*, Ann. Statist. 15, 995–1012, [doi](https://doi.org/10.1214/aos/1176350488) | In $L^1$ no rule has a uniform rate over all decreasing densities, if the height times the length is not bounded (Theorem 1, p. 1000, and Remark 4, p. 1004) | Partly: limits at a fixed $f$ are not uniform. Another loss | Earlier |
| Arlot (2019), *Minimal penalties and the slope heuristics: a survey*, J. SFdS 160, 1–106, [arXiv](https://arxiv.org/abs/1901.07277) | It lists the optimal constant of the penalty for change points as open (p. 70) | An open problem next to ours, which our result does not settle | Earlier |

**A gap.** No source was found for equal bins and squared error at a density with jumps, where one expects a loss of order $n^{-1/2}$.

## Are our main theorems in print?

The statements and their marks are in the entries. "Not found in this search" says only that: the search was limited, and several old papers could not be opened.

### [The best partition for the sample](../entries/oracle-loss.md)

| Our statement | Found |
|:--|:--|
| Theorem A, one formula | Not found in this search. For fixed bins the integral $J$ is Kogure's. The change of units behind it is standard |
| Theorem B, from a price to a budget | Not found in this search in this form. It is Lagrange duality, which is standard |
| Lemma, best places | For $p=2$ the density $\lvert f'\rvert^{2/3}$ is classical (Barrow and Smith). For general $p$ with the weights $f$: not found in this search. The proof is Hölder's inequality |
| Theorem C, large budgets | Not found in this search |
| Other weights in the loss | Not found in this search |
| Theorem 1, the least loss tends to $CJ$ | Not found in this search. The same yardstick, over smaller lists and without a limit, is in Stone, Celisse, Lerasle, and Arlot and Lerasle |
| One third of the least loss is bias | Not found in this search |
| The constant $C$ and its bounds | Not found in this search |
| The best bins fixed before the data: $C_{\rm fix}J$ | **Found**: Kogure (1987), Theorem 1, for smoother $f$. For all of $H^1[0,1]$: not found in this search |
| The best equal bins: $C_{\rm fix}(\int f'^2)^{1/3}$ | **Found**: Scott (1979), by the abstract, and Freedman and Diaconis (1981), by other papers. Their conditions were not read |
| The factor in sample sizes | Not found in this search |
| Theorem 2, the threshold $n^{1/3}$ for the number of bins | Not found in this search |
| Theorem 3, the whole curve | Not found in this search |
| Theorem 4, many bins, with the power $\nu^{-5}$ | Not found in this search |
| Very few bins: $\frac1{12}I_2^3$ | The value is **found** as best approximation without noise (Burchard and Hale, Theorem 1.1). That hindsight gains nothing there: not found in this search |
| Theorems 5 to 7, allowed edges fixed before the data | Not found in this search |
| More than $n^{1/3}$ edges, the orders $(nm)^{-1/2}$ and $m^{-1}$ | Not found in this search |
| Theorem 8, any fine set of allowed edges | Not found in this search |

### [The number of fitted bins](../entries/bin-number.md)

| Our statement | Found |
|:--|:--|
| Theorem 1, the factor four | The identity for one cut is **found**: Groeneboom (2011) and Janson (2012). As a correction of AIC, or for several cuts: not found in this search |
| The correction is of order $n^{-2/3}$ for fixed $k$ | **Found**: Moss (2015), Proposition 4.9.2 |
| Theorem 2, when the perfect correction matches hindsight | Not found in this search |
| Corollary 3, closest to a spline | Not found in this search for fitted bins. The triangle inequality behind it is standard |
| Theorem 4, two halves | Not found in this search. Estimating the gap by resampling is known for fixed cuts (Arlot 2009) |
| Theorem 5, hold-out | Not found in this search for fitted cuts of these widths. For small lists of models similar results are known (Celisse, Arlot and Lerasle) |
| Charging the shortest bins | Not found in this search |
| Likelihood (section 4) | Not found in this search. The penalty studied there is that of Rozenholc, Mildenberger and Gather |
| Theorem 6, hindsight over the number loses to equal bins | Not found in this search as a theorem. Birgé and Rozenholc (2006), p. 25, say in words that a factor $\log N$ for the search often destroys the gain of unequal bins, and simulations show it (Rozenholc et al. 2010) |
| Theorem 7, a number of bins is a price per bin | Not found in this search |

## Where I looked

Crossref, the arXiv listing and full texts, OpenAlex, Semantic Scholar, Numdam, HAL, the Berkeley report server and web search. Terms: optimal histogram, irregular and variable bins, hindsight and oracle partition, number of bins and of segments, free knots, candidate cuts on a grid, cube root, optimism, minimal penalty, taut string, dyadic CART, Kakutani.

**Refused or not reachable**, and not tried another way: Springer, Project Euclid (no full texts), J-STAGE, the Internet Archive, and the sites of Dortmund, Kyoto, Orsay, Yale, Carnegie Mellon, Göttingen, Pompeu Fabra, Eindhoven, Devroye, Nobel and Walther.

What could not be opened is in [Papers to fetch](../../literature/to-fetch.md).
