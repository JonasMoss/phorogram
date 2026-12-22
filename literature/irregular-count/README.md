# How many occupied bins does the irregular histogram oracle use?

**Literature check for the [count theorem](../../oracle/note/count-growth.tex) and its [Lean formalization](../../oracle/COUNT-LEAN.md).** The closest precedents I found cover the samplewise criterion, the partition family, and the optimal count under a different loss. I found no result giving the occupied count of the samplewise squared-error minimizer over all interval partitions. This is a targeted search, so priority remains open.

## The question to distinguish

For iid data from $f(x)=1/2+x$ on $[0,1]$, let $H_P$ put the empirical mass of each interval uniformly over it. Define

$$
L_X(P)=\int_0^1 (H_P-f)^2,\qquad m_X(P)=\sum_{I\in P}\mathbf 1\{N_X(I)>0\}.
$$

On a grid with $G$ cells, allow any subset of the $G-1$ interior knots. Minimize $L_X(P)$ for the observed sample, then count occupied bins. Both the smallest and largest counts among minimizers have expectation of order $n^{2/3}$ for $G\ge Dn^2$. The lower bound holds with high probability simultaneously for all such grids. The upper bound even controls the expected supremum over all grid resolutions.

With unrestricted knots an optimizer can fail to exist. Take the smallest and largest counts among partitions with $L_X(P)<\inf_Q L_X(Q)+\varepsilon$, then let $\varepsilon\downarrow0$ at fixed sample. Both limiting counts have expectation of order $n^{2/3}$. The lower bound already applies within $cn^{-3}$ of the infimum.

**Why this is surprising.** The usual bias and variance calculation for regular histograms gives order $n^{1/3}$ bins and risk of order $n^{-2/3}$. Even for this linear density, a histogram that minimizes the realized loss uses many more occupied bins. Matching the risk rate alone puts no such lower bound on the count. Transferring an oracle risk constant to a pilot also leaves the pilot's count open.

## Read these first

Page numbers count from the first page of each linked file, including covers. The middle column states what each comparison establishes.

| Local copy | Relevance | Original |
|---|---|---|
| [Arlot & Lerasle (2016)](arlot-lerasle-2016-v-fold.pdf#page=19) | **Same criterion, explicit comparison.** pp. 18–19, §6.1, Fig. 2 and Table 1. The oracle minimizes true squared error per sample. They compare regular partitions with Dya2, two regular pieces with dyadic bin counts and one movable change point. They report risk. Their “Best” is the best procedure in the experiment. | [JMLR](https://jmlr.org/papers/volume17/14-296/14-296.pdf) |
| [Lerasle (2012)](lerasle-2012-optimal-model-selection.pdf#page=9) | **Same criterion.** p. 3 defines the realized-loss oracle. For adapted histograms, Corollary 4.1 (p. 9) uses polynomial collection size [PC] (p. 7) and [Ada] (p. 8), including a minimum cell measure of order at least $1/n$, plus risk assumptions. Its conclusion compares the penalized selector’s loss with oracle loss. | [Numdam](https://www.numdam.org/item/10.1214/11-AIHP425.pdf) |
| [Celisse (2014)](celisse-2014-optimal-cross-validation.pdf#page=12) | **Same criterion.** pp. 12–14, §§3.1.1–2. The oracle minimizes the loss of fitted estimators. The cross-validation result imposes polynomial collection size and model regularity. With $G$ grid cells, our class has $2^{G-1}$ partitions. | [Reprint](https://arxiv.org/pdf/0811.0802) |
| [Birgé (2013 version)](birge-2013-l2-selection.pdf#page=10) | **Same grid family.** p. 10 explicitly considers all subsets of a regular grid of potential breakpoints. Equation (4.2), p. 17, bounds risk for a selection procedure using sample splitting with partition weights. The size of a comparator enters the bound. The dimension of the realized minimizer is a separate question. | [arXiv](https://arxiv.org/pdf/0808.1416) |
| [Rozenholc, Mildenberger & Gather (2009 report)](rozenholc-mildenberger-gather-2009-combining.pdf#page=12) | **Practical count restriction.** pp. 9, 12, 16. Penalized likelihood. For computational reasons the proposed greedy finest partition has $\lfloor\max(n^{1/3},100)\rfloor$ bins when this is below $n$. This implementation precludes $n^{2/3}$ occupied bins asymptotically. [Published article (2010)](https://doi.org/10.1016/j.csda.2010.04.021). | [Dortmund](https://eldorado.tu-dortmund.de/server/api/core/bitstreams/1fc6901c-f67b-41d1-a4bf-3fc91f1819a1/content) |
| [Kanazawa (1993)](kanazawa-1993-sample-spacings.pdf#page=19) | **An explicit optimal count.** §6, pp. 17–19, Theorem 2. The author’s exposition of the sample-spacing method gives a cube-root formula for the number of cells minimizing *mean Hellinger distance*, subject to smoothness and a spacing constraint. The partition itself can depend on the data. | [Kyoto](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0842-08.pdf) |

For the pre-sample benchmark see [Kogure (1987)](../kogure-1987-optimal-cells.pdf#page=2), [Kogure (1989)](../kogure-1989-histograms.pdf) and the [earlier review](../../splines/notes/literature-histograms.md). For regular penalized likelihood see [Birgé & Rozenholc (2006)](../birge-rozenholc-2006-regular.pdf).

## French model selection and related theses

| Local copy | Relevance | Original |
|---|---|---|
| [Castellan (1999)](castellan-1999-modified-akaike.pdf#page=12) | Orsay report 99.61, *Modified Akaike’s criterion for histogram density estimation*. Theorem 3.2 on p. 12 and the irregular case on p. 14 give Hellinger risk control for penalized maximum likelihood with weights reflecting the family of partitions. See also p. 2 on Kanazawa. Converted locally from the [archived report](https://www.imo.universite-paris-saclay.fr/~biblio/pub/1999/abs/ppo1999_61.html). | [PostScript](https://www.imo.universite-paris-saclay.fr/~biblio/pub/1999/fic/ppo_1999_61.ps) |
| [Massart (2000)](massart-2000-concentration.pdf#page=37) | p. 37 treats all coarsenings of a regular grid. Useful explanation of why the number of candidate partitions matters in the penalty. | [Numdam](https://www.numdam.org/article/AFST_2000_6_9_2_245_0.pdf) |
| [Baraud & Birgé (2006 preprint)](baraud-birge-2006-intensity.pdf#page=12) | p. 12, Theorem 1. Hellinger-type risk for histogram selection with model weights, including countable collections of interval partitions. Useful for the Poisson setting. | [arXiv](https://arxiv.org/pdf/math/0608663) |
| [Magalhães (2015)](magalhaes-2015-thesis.pdf#page=192) | Paris-Sud thesis, p. 192. The SI collection consists of irregular maximum-likelihood histograms with the number of bins capped at 100 in this experiment. | [Orsay](https://www.imo.universite-paris-saclay.fr/select/phd/nelothese.pdf) |
| [Moss (2015)](moss-2015-thesis.pdf#page=132) | Oslo thesis, §4.5, pp. 105–106 for split-point asymptotics at fixed $k$. §4.7, pp. 132–134 discusses tiny spacings, spikes in the empirical contrast and pre-smoothing. This bears directly on the motivation for a pilot. | [NVA](https://nva.sikt.no/registration/019c947b1f39-1b9166fd-c155-4d6f-b315-221bc643c164) |
| [Maillard (2021 preprint)](maillard-2021-local-asymptotics.pdf#page=4) | pp. 1–4. Local fluctuations of the cross-validation criterion around an optimal dimension for trigonometric series. Relevant to how selection and risk can differ. | [arXiv](https://arxiv.org/pdf/2106.09962) |

## Other uses of the bin count

| Local copy | Relevance | Original |
|---|---|---|
| [Lugosi & Nobel (1996)](lugosi-nobel-1996-data-driven.pdf#page=8) | p. 8, Theorem 1. Sublinear cell growth is a hypothesis for consistency of data-dependent partition estimators. | [Author copy](https://nobel.web.unc.edu/wp-content/uploads/sites/13591/2017/01/histdens.pdf) |
| [Herrholz (2010)](herrholz-2010-thesis.pdf#page=31) | p. 31 and Ch. 2. Minimize the bin count subject to fitting a tube around the empirical CDF. | [German National Library](https://d-nb.info/1010778951/34) |
| [Li, Munk, Sieling & Walther (2020)](li-et-al-2020-essential.pdf#page=10) | p. 10, Theorem 6. The essential histogram minimizes the number of bins in a multiscale confidence set. The count recovery result concerns piecewise constant truth. | [Biometrika copy](https://www.gwalther.su.domains/esshist.pdf) |
| [Luosto, Giurcăneanu & Kontkanen (2012)](luosto-et-al-2012-comparative.pdf#page=1) | Comparison of penalized likelihood and normalized maximum likelihood selection for irregular histograms. | [Auckland](https://www.cs.auckland.ac.nz/~cgiu216/PAPERS/Luosto_Giurcaneanu_Kontkanen_ITW_2012.pdf) |
| [Zelaya Mendizábal, Boullé & Rossi (2021)](zelaya-et-al-2021-histogrammes.pdf#page=2) | Short French introduction to irregular histogram construction via minimum description length. | [HAL](https://hal.science/hal-03912226/document) |
| [Zelaya Mendizábal, Boullé & Rossi (2022 preprint)](zelaya-et-al-2022-g-enum.pdf#page=1) | Longer treatment of G-Enum selection and computation for large datasets. | [arXiv](https://arxiv.org/pdf/2212.13524) |
| [Gokmen & Lyhagen (2024)](gokmen-lyhagen-2024-restricted-aic.pdf#page=1) | Restricted AIC for irregular histograms. A proposed rule for choosing the number of bins. | [PLOS ONE](https://journals.plos.org/plosone/article/file?id=10.1371/journal.pone.0289822&type=printable) |
| [Simensen, Christensen & Hjort (2026)](simensen-et-al-2026-random.pdf#page=7) | p. 7, Theorems 1–2. Hellinger consistency and rates for a Bayesian irregular histogram estimator. | [KIT](https://publikationen.bibliothek.kit.edu/1000191638/177587406) |

## Search scope and remaining uncertainty

I searched English and French terms for irregular or variable-cell histograms, optimal cell counts, realized-loss oracles, model dimension, partition selection, minimum bin counts and penalized likelihood. I followed bibliographies and looked for dissertations as well as journal papers. The [citation leads](citing-works.csv) contain 172 links to 164 distinct OpenAlex works returned for three seeds, [Rozenholc et al.](https://openalex.org/W1997597503), [Lerasle](https://openalex.org/W2073455768) and [Celisse](https://openalex.org/W2024176619). These are metadata for screening. Only selected texts were examined. Citation lists are incomplete and can include multiple versions.

Two further leads are [Celisse’s dissertation](https://genome.jouy.inra.fr/ssb/publications/documents/these-celisse.pdf#page=93) on nonregular histograms and [Barron, Birgé & Massart (1999)](https://www.stat.yale.edu/~arb4/publications_files/BarronBirgeMassart.pdf) on penalized selection. I could not retrieve full local copies of those two works. The Castellan file here is the 1999 report. I have not checked the full dissertation.

A precise claim for the draft would be *For a linear density, we show that the expected number of occupied bins of the samplewise squared-error oracle is of order $n^{2/3}$.* Give the grid or limiting-count convention alongside it. I would leave out a claim of priority.
