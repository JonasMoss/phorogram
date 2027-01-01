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
| Chow, Geman and Wu (1983), *Consistent cross-validated density estimation* | [doi](https://doi.org/10.1214/aos/1176346053), free | Cross-validation, consistency |
| Yao (1988), *Estimating the number of change-points via Schwarz' criterion* | [doi](https://doi.org/10.1016/0167-7152%2888%2990118-6) | Number of change points |
| Yao and Au (1989), Sankhyā A 51, 370–381 | none | Limit laws at true jumps. No DOI found |
| Hinkley (1970), *Inference about the change-point in a sequence of random variables* | [doi](https://doi.org/10.1093/biomet/57.1.1) | One true jump |
| Zhang and Siegmund (2007), *A modified Bayes information criterion with applications to the analysis of comparative genomic hybridization data* | [doi](https://doi.org/10.1111/j.1541-0420.2006.00662.x) | A price for change points |
| Ninomiya (2015), *Change-point model selection via AIC* | [doi](https://doi.org/10.1007/s10463-014-0481-x) | AIC at jumps |
| Shen and Ye (2002), *Adaptive model selection* | [doi](https://doi.org/10.1198/016214502753479356) | Search and degrees of freedom |
| Groeneboom (1983), *The concave majorant of Brownian motion* | [doi](https://doi.org/10.1214/aop/1176993450), free | Concave majorant of Brownian motion |
| Groeneboom (1988), *Limit theorems for convex hulls* | [doi](https://doi.org/10.1007/BF00342231), free | Number of vertices of convex hulls |
| Breiman (1996), *Technical note: Some properties of splitting criteria* | [doi](https://doi.org/10.1007/BF00117831), free | Splitting criteria |
| Donoho and Johnstone (1995), *Adapting to unknown smoothness via wavelet shrinkage* | [doi](https://doi.org/10.1080/01621459.1995.10476626) | Adaptive shrinkage |
| Birgé and Massart (2000), *An adaptive compression algorithm in Besov spaces* | [doi](https://doi.org/10.1007/s003659910001) | Adaptive approximation |
| Zhao, Krishnaiah and Chen (1990), *Almost sure $L_r$-norm convergence for data-based histogram density estimates* | [doi](https://doi.org/10.1137/1135057) | Data-based histograms. The DOI is the English translation |
| Kim and Van Ryzin (1975), *Uniform consistency of a histogram density estimator and modal estimation* | [doi](https://doi.org/10.1080/03610917508548363) | Data-based histograms |
| Mammen and van de Geer (1997), *Locally adaptive regression splines* | [doi](https://doi.org/10.1214/aos/1034276635), free | Splines with chosen knots |

## Exploration: rough densities

For the [note on the largest class](../oracle/explore/which-densities.md). The references are in Paperpile, the PDFs are missing. Checked on 1 January 2027.

| Paper | Link | Why |
|:--|:--|:--|
| Burchard (1977), *On the degree of convergence of piecewise polynomial approximation on optimal meshes* | [doi](https://doi.org/10.1090/S0002-9947-1977-0481758-4) | The sequel to Burchard and Hale. Matters most |
| Cohen, DeVore, Kerkyacharian and Picard (2001), *Maximal spaces with given rate of convergence for thresholding algorithms* | [doi](https://doi.org/10.1006/acha.2000.0333) | Largest class for a given rule |
| Kerkyacharian and Picard (2000), *Thresholding algorithms, maxisets and well-concentrated bases* | [doi](https://doi.org/10.1007/BF02595738) | The same |
| Donoho, Johnstone, Kerkyacharian and Picard (1996), *Density estimation by wavelet thresholding* | [doi](https://doi.org/10.1214/aos/1032894451) | Free. The logarithm at the border |
| Pence and Smith (1982), *Asymptotic properties of best $L_p[0,1]$ approximation by splines* | [doi](https://doi.org/10.1137/0513030) | Exact limits without noise |
| Brudnyi, *Multivariate functions of bounded $(k,p)$-variation* | [doi](https://doi.org/10.1515/9783110918298.37) | The space $V$ |
| Brudnyi (2003), *Taylor spaces: approximation space theory approach* | [doi](https://doi.org/10.1142/9789812704450_0009) | The space $V$ |
| Calderón and Zygmund (1961), *Local properties of solutions of elliptic partial differential equations* | [doi](https://doi.org/10.4064/sm-20-2-181-225) | Slope almost everywhere |
| Delyon and Juditsky (1996), *On minimax wavelet estimators* | [doi](https://doi.org/10.1006/acha.1996.0017) | Rates at the border |
| Lepski, Mammen and Spokoiny (1997), *Optimal spatial adaptation to inhomogeneous smoothness* | [doi](https://doi.org/10.1214/aos/1069362731) | Free. Rates for rough functions |

Without a DOI, and not in Paperpile: Brudnyi (1971), *Spaces defined by local approximations*, Trudy Moskov. Mat. Obshch.

## Third: for the entries on the best partition, freedom and equal bins

The first six matter most.

| Paper | Link | Why |
|:--|:--|:--|
| Dwass (1961), *Random crossings of cumulative distribution functions* | [doi](https://doi.org/10.2140/pjm.1961.11.127), free | May have the law of the number of free cuts for the uniform density |
| Dwass (1959), *The distribution of a generalized $D_n^+$ statistic* | [doi](https://doi.org/10.1214/aoms/1177706085), free | The same |
| Nair, Shepp and Klass (1986), *On the number of crossings of empirical distribution functions* | [doi](https://doi.org/10.1214/aop/1176992444), free | The same |
| Grund, Hall and Marron (1994), *Loss and risk in smoothing parameter selection* | [doi](https://doi.org/10.1080/10485259408832605), [free copy](https://conservancy.umn.edu/bitstreams/7f7a171d-eb38-4674-877b-ae12945ecdb8/download) | Loss against risk to second order |
| Mammen (1990), *A short note on optimal bandwidth selection for kernel estimators* | [doi](https://doi.org/10.1016/0167-7152%2890%2990090-t) | The same |
| Simonoff and Udina (1997), *Measuring the stability of histogram appearance when the anchor position is changed* | [doi](https://doi.org/10.1016/S0167-9473%2896%2900040-0), [free copy](http://hdl.handle.net/10230/655) | What the origin does to the loss |
| Jones (1991), *The roles of ISE and MISE in density estimation* | [doi](https://doi.org/10.1016/0167-7152%2891%2990163-l) | Loss against risk |
| Hall and Marron (1991), *Local minima in cross-validation functions* | [doi](https://doi.org/10.1111/j.2517-6161.1991.tb01822.x) | How rough the score is near its minimum |
| Dwass (1974), *Poisson process and distribution-free statistics* | [doi](https://doi.org/10.2307/1426298) | Poisson walks for empirical distribution functions |
| Neveu and Pitman (1989), *Renewal property of the extrema and tree property of the excursion of a one-dimensional Brownian motion*, Séminaire de Probabilités XXIII | none | The solved relative of the problem with a price. DOI not found |
| Kempe (2004), *Statistical analysis of discontinuous phenomena with Potts functionals*, thesis | [doi](https://doi.org/10.5282/edoc.2334) | Any result on the jumps of pure noise |
| Wittich, Kempe, Winkler and Liebscher (2008), *Complexity penalized least squares estimators: analytical results* | [doi](https://doi.org/10.1002/mana.200510627) | The same |
| Cohen, Daubechies, Guleryuz and Orchard (2002), *On the importance of combining wavelet-based nonlinear approximation with coding strategies* | [doi](https://doi.org/10.1109/TIT.2002.1013132) | The logarithm for saying where the pieces are |
| Prandoni and Vetterli (1999), *Approximation and compression of piecewise smooth functions* | [doi](https://doi.org/10.1098/rsta.1999.0449), [free copy](https://infoscience.epfl.ch/bitstreams/5d9229c0-47ad-4280-9a2a-8dfa8aeb7e36/download) | Bits for free break points |

## Fourth: for the citations of the survey

| Paper | Link | Why |
|:--|:--|:--|
| Cline and Hart (1991), *Kernel estimation of densities with discontinuities or discontinuous derivatives* | [doi](https://doi.org/10.1080/02331889108802286) | The rate of kernel estimates at a jump |
| van Eeden (1985), *Mean integrated squared error of kernel estimators when the density and its derivative are not necessarily continuous* | [doi](https://doi.org/10.1007/bf02481114) | The same |
| Lecoutre (1985), *The $L_2$-optimal cell width for the histogram* | [doi](https://doi.org/10.1016/0167-7152%2885%2990060-4) | Conditions for the best equal bins |
| Terrell and Scott (1985), *Oversmoothed nonparametric density estimates* | [doi](https://doi.org/10.1080/01621459.1985.10477163) | The least number of equal bins |
