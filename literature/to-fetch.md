# Papers to fetch

**What the literature check still needs.** The papers live in the owner's Paperpile library, not in this repository. This is the one list of what is missing there.
When a paper arrives and has been read, delete its row and put the finding in the check it belongs to: [equal bins and penalties](bins-and-penalties.md), [trees and hindsight](trees-and-hindsight.md), [bin counts](irregular-count/README.md) or [the taut string](taut-string.md).

The papers that mattered most for what we may call new have been read in their relevant parts. The checks say which parts were not.

*Compared with the library on 1 January 2027 by an AI agent, by title. The papers that came on that day were also opened to see that all pages are there. A paper filed under a wrong name would show as missing. The column "Why" is what we hope to learn, not what the paper says. "Free" means that the publisher is listed as giving free access.*

## First: needed for the survey and the closest methods

| Paper | Link | Why |
|:--|:--|:--|
| Devroye and Lugosi (2001), *Combinatorial methods in density estimation*, chapter 10, *Additive estimates and data splitting*, pp. 98–107 | [the chapter](https://doi.org/10.1007/978-1-4613-0125-7_10) | Section 10.3 is on histograms, p. 103. **The library copy has only the front matter** |
| Breiman, Friedman, Olshen and Stone (1984), *Classification and regression trees*, chapter 11, *Construction of trees from a learning sample*, pp. 297–317 | [the chapter](https://doi.org/10.1201/9781315139470-11) | Theorem 11.1, and section 11.8, p. 313, on end cuts. **The library copy has only the front matter and the references** |

## Second: to cite correctly, when convenient

| Paper | Link | Why |
|:--|:--|:--|
| Bowman (1984), *An alternative method of cross-validation for the smoothing of density estimates* | [doi](https://doi.org/10.1093/biomet/71.2.353) | Cross-validation |
| Marron (1985), *An asymptotically efficient solution to the bandwidth problem of kernel density estimation* | [doi](https://doi.org/10.1214/aos/1176349653), free | Cross-validation |
| Yao (1988), *Estimating the number of change-points via Schwarz' criterion* | [doi](https://doi.org/10.1016/0167-7152%2888%2990118-6) | Number of change points |
| Yao and Au (1989), Sankhyā A 51, 370–381 | none | Limit laws at true jumps. No DOI found |
| Hinkley (1970), *Inference about the change-point in a sequence of random variables* | [doi](https://doi.org/10.1093/biomet/57.1.1) | One true jump |
| Zhang and Siegmund (2007), *A modified Bayes information criterion with applications to the analysis of comparative genomic hybridization data* | [doi](https://doi.org/10.1111/j.1541-0420.2006.00662.x) | A price for change points |
| Ninomiya (2015), *Change-point model selection via AIC* | [doi](https://doi.org/10.1007/s10463-014-0481-x) | AIC at jumps |
| Shen and Ye (2002), *Adaptive model selection* | [doi](https://doi.org/10.1198/016214502753479356) | Search and degrees of freedom |
| Donoho and Johnstone (1995), *Adapting to unknown smoothness via wavelet shrinkage* | [doi](https://doi.org/10.1080/01621459.1995.10476626) | Adaptive shrinkage |
| Birgé and Massart (2000), *An adaptive compression algorithm in Besov spaces* | [doi](https://doi.org/10.1007/s003659910001) | Adaptive approximation |
| Zhao, Krishnaiah and Chen (1990), *Almost sure $L_r$-norm convergence for data-based histogram density estimates* | [doi](https://doi.org/10.1137/1135057) | Data-based histograms. The DOI is the English translation |
| Kim and Van Ryzin (1975), *Uniform consistency of a histogram density estimator and modal estimation* | [doi](https://doi.org/10.1080/03610917508548363) | Data-based histograms |
| Autin, Freyermuth and von Sachs (2011), *Ideal denoising within a family of tree-structured wavelet estimators* | [doi](https://doi.org/10.1214/11-EJS628), free | Trees of wavelet coefficients |
| Baraniuk (1999), *Optimal tree approximation with wavelets* | [doi](https://doi.org/10.1117/12.366780) | Best tree of wavelet coefficients |
| Baraniuk, DeVore, Kyriazis and Yu (2002), *Near best tree approximation* | [doi](https://doi.org/10.1023/A:1014554317692) | May have explicit factors for dyadic trees |
| Galatenko (2012), *A tree labeling problem with an application to optimal approximation of continuous functions* | [doi](https://doi.org/10.1134/S0001434612010038) | Fewest dyadic intervals for a given error |

## Exploration: rough densities

For the [note on the largest class](../oracle/explore/which-densities.md). The references are in Paperpile, and seven of ten missing PDFs came on 1 January 2027. These three are hard to find and not needed.

| Paper | Link | Why |
|:--|:--|:--|
| Brudnyi, *Multivariate functions of bounded $(k,p)$-variation* | [doi](https://doi.org/10.1515/9783110918298.37) | The space $V$ |
| Brudnyi (2003), *Taylor spaces: approximation space theory approach* | [doi](https://doi.org/10.1142/9789812704450_0009) | The space $V$ |
| Calderón and Zygmund (1961), *Local properties of solutions of elliptic partial differential equations* | [doi](https://doi.org/10.4064/sm-20-2-181-225) | Slope almost everywhere |

Without a DOI, and not in Paperpile: Brudnyi (1971), *Spaces defined by local approximations*, Trudy Moskov. Mat. Obshch.

## Third: for the entries on the best partition, freedom and equal bins

The two by Grund, Hall and Marron (1994) and Mammen (1990) matter most.

| Paper | Link | Why |
|:--|:--|:--|
| Dwass (1959), *The distribution of a generalized $D_n^+$ statistic* | [doi](https://doi.org/10.1214/aoms/1177706085), free | May have the birthday law written out. Dwass (1961) has it in substance |
| Nair, Shepp and Klass (1986), *On the number of crossings of empirical distribution functions* | [doi](https://doi.org/10.1214/aop/1176992444), free | The same |
| Grund, Hall and Marron (1994), *Loss and risk in smoothing parameter selection* | [doi](https://doi.org/10.1080/10485259408832605), [free copy](https://conservancy.umn.edu/bitstreams/7f7a171d-eb38-4674-877b-ae12945ecdb8/download) | Loss against risk to second order |
| Mammen (1990), *A short note on optimal bandwidth selection for kernel estimators* | [doi](https://doi.org/10.1016/0167-7152%2890%2990090-t) | The same |
| Jones (1991), *The roles of ISE and MISE in density estimation* | [doi](https://doi.org/10.1016/0167-7152%2891%2990163-l) | Loss against risk |
| Hall and Marron (1991), *Local minima in cross-validation functions* | [doi](https://doi.org/10.1111/j.2517-6161.1991.tb01822.x) | How rough the score is near its minimum |
| Dwass (1974), *Poisson process and distribution-free statistics* | [doi](https://doi.org/10.2307/1426298) | Poisson walks for empirical distribution functions |
| Neveu and Pitman (1989), *Renewal property of the extrema and tree property of the excursion of a one-dimensional Brownian motion*, Séminaire de Probabilités XXIII | none | The solved relative of the problem with a price. DOI not found |
| Wittich, Kempe, Winkler and Liebscher (2008), *Complexity penalized least squares estimators: analytical results* | [doi](https://doi.org/10.1002/mana.200510627) | Any result on the jumps of pure noise |
| Cohen, Daubechies, Guleryuz and Orchard (2002), *On the importance of combining wavelet-based nonlinear approximation with coding strategies* | [doi](https://doi.org/10.1109/TIT.2002.1013132) | The logarithm for saying where the pieces are |
| Plaskota (2018), *On linear versus nonlinear approximation in the average case setting* | [doi](https://doi.org/10.1007/978-3-319-72456-0_46) | What is known on free knots for random functions |
| Ferger and Venz (2017), *Density estimation via best $L^2$-approximation on classes of step functions* | [doi](https://doi.org/10.14736/kyb-2017-2-0198) | Best step functions from a sample |
| Hall, Kerkyacharian and Picard (1999), *A note on the wavelet oracle* | [doi](https://doi.org/10.1016/S0167-7152%2898%2900282-X) | What the oracle means |
| Wu and Zhou (2013), *Model selection and sharp asymptotic minimaxity* | [doi](https://doi.org/10.1007/s00440-012-0424-5) | Exact constants for model selection |
| Jones (1995), *On two recent papers of Y. Kanazawa* | [doi](https://doi.org/10.1016/0167-7152%2894%2900183-9) | To cite Kanazawa (1993) correctly |
| Chiu and Marron (1990), *The negative correlations between data-determined bandwidths and the optimal bandwidth* | [doi](https://doi.org/10.1016/0167-7152%2890%2990014-X) | Kernels: do the usual scores lean the wrong way there too? |
| Hall (1987), *Cross-validation and the smoothing of orthogonal series density estimators* | [doi](https://doi.org/10.1016/0047-259X%2887%2990001-7) | Cross-validation over a discrete index |
| Kneip (1994), *Ordered linear smoothers* | [doi](https://doi.org/10.1214/aos/1176325498), free | Known only through another paper |
| Scott and Terrell (1987), *Biased and unbiased cross-validation in density estimation* | [doi](https://doi.org/10.1080/01621459.1987.10478550) | The source of a rule in our table |
| Kou (2003), *On the efficiency of selection criteria in spline regression* | [doi](https://doi.org/10.1007/s00440-003-0277-z) | Compares rules |
| Girard (1998), *Asymptotic comparison of (partial) cross-validation, GCV and randomized GCV in nonparametric regression* | [doi](https://doi.org/10.1214/aos/1030563988), free | Ranks rules by their distance to hindsight |
