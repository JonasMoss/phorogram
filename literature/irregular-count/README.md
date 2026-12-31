# How many occupied bins does the irregular histogram oracle use?

*Two searches by an AI agent. No human has read this. The [second](#second-search-contents-ties-prices-and-grids), of 31 December 2026, serves the entry [What the best partition looks like](../../oracle/entries/best-partition.md).
The first is older and was made for one density. It starts below.*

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

The linear density above was the first case. The entry now has a limit for every $H^1$ density on $[0,1]$ ([Theorem 1](../../oracle/entries/best-partition.md#1-the-number-of-bins)). State the grid or limiting-count convention with it, and leave out a claim of priority.

## Second search: contents, ties, prices and grids

*31 December 2026, for the entry [What the best partition looks like](../../oracle/entries/best-partition.md). "Not found" means a limited search, not that a result is new.*

**Short answer.** The ingredients are classical: returns of a random walk, the Borel law, the first shared birthday. An exactly solved relative of the problem with a price exists, for another cost. The results on the best partition itself were not found.

**Marks.** O: the cited statement was read in the full text. Pages count the pages of the arXiv PDF.

| Our statement | Closest earlier result | Verdict |
|---|---|---|
| The number of bins is about $\kappa n^{2/3}\int(f\lvert f'\rvert)^{1/3}$ | See the first search. **O** Boysen, Liebscher, Munk and Wittich (2007), [arXiv:math/0609347](https://arxiv.org/abs/math/0609347): least squares with a price per jump, as the price varies. They prove consistency, and have no law for the number of jumps of the noise | Not found |
| Most bins have few observations, with the Borel law | **O** The law itself is classical, see Janson, [arXiv:1112.0510](https://arxiv.org/abs/1112.0510), (11.28), and Diaconis and Hicks, [arXiv:1611.09821](https://arxiv.org/abs/1611.09821), p. 5, where it is the limit of a law for parking functions | The law is known. Not found for bins |
| Uniform density: $m^++1$ is the first shared birthday | **O** Aldous and Pitman, [arXiv:math/0402399](https://arxiv.org/abs/math/0402399), p. 6, code a random map by a walk, with one excursion for each tree. The [remark below](#bins-are-trees) turns this into our law | The law is known for random maps. How often an empirical distribution function meets a line is an old question, and three papers on it could not be opened. So our law may be in them |
| A price $s$ per bin gives order $s^{-1/6}$ bins, and raises the cost by order $s^{5/6}$ | **O** Dunlap, [arXiv:1511.03633](https://arxiv.org/abs/1511.03633), Theorem 1, p. 1: the greatest value of $\sum\lvert\Delta W\rvert$ minus $\lambda$ per cut, on $[0,1]$, has mean $\lambda^{-1}+O(\lambda)$. On p. 2 he says that his method fails for other powers of $\lvert\Delta W\rvert$. **O** Collin, Giacomin and Hu, [arXiv:2305.12413](https://arxiv.org/abs/2305.12413), Remark 2.1, p. 6, after Neveu and Pitman (1989): the $\lambda$-extrema of $W$ form a renewal process with mean gap $\lambda^2$ | Not found for our cost. See [the comparison](#a-relative-that-is-solved) |
| Normal limit for the number, variance about $0.375\,n$ | Nothing | Not found |
| On a grid the number grows like $n^{4/15}G^{1/5}$ | Nothing. The papers on segmentation restrict cuts to a grid for computing, and do not ask what it does to the number | Not found |

### Bins are trees

**Remark** (**Paper**, not refereed). *Take the uniform density and the finest best partition. The contents of its bins, in order, have the joint law of the sizes of the trees of a uniformly random map of $\{1,\dots,n\}$ to itself, listed in random order. So a bin with $k$ observations is like a tree with $k$ points.*

In a map, follow any point: it ends in a cycle. The points on cycles are the roots, and every other point hangs on one of them. This gives the trees.

*Proof.* The finest best partition cuts wherever the empirical distribution function meets the line $F(t)=t$ ([step densities](../../oracle/notes/step-counts.md)). It can do so only at $t=j/n$, when exactly $j$ observations are below. So let $c_i$ be the number of observations in $((i-1)/n,i/n]$.
The cuts are the returns to zero of $\sum_{i\le j}(c_i-1)$, and $(c_1,\dots,c_n)$ has the law of independent Poisson variables of mean one, given that their sum is $n$.
Let $T(z)=\sum_{k\ge1}k^{k-1}z^k/k!$, so that $T=ze^T$. Without the condition, the walk is at zero at time $k$ with probability $e^{-k}k^k/k!$, and $\sum_{k\ge0}k^kz^k/k!=1/(1-T(z))$. By the renewal equation the first return is at time $k$ with probability $e^{-k}k^{k-1}/k!$.
So the bins have contents $k_1,\dots,k_r$ with probability
$$\frac{n!}{n^n}\prod_{i=1}^r\frac{k_i^{k_i-1}}{k_i!}.$$
There are $k^{k-1}$ rooted trees on $k$ labelled points. So this counts the ordered lists of $r$ rooted trees on $\{1,\dots,n\}$ with these sizes, divided by $n^n$. A map is a set of rooted trees with a permutation of the roots, and a set of $r$ trees has as many permutations as orders. $\square$

All cases with $n\le5$ were also compared by listing every map (sizes without their order).

This explains both classical laws at once. The number of trees is the number of points on cycles, which has the birthday law. For large $n$ the size of a tree has the Borel law, which is the total size of a critical Poisson family tree.

### A relative that is solved

Compare the two problems for a Brownian path, with a price for each cut:

| | Dunlap | Ours |
|:--|:--|:--|
| Value of a piece | $\lvert\Delta W\rvert$, to be made large | $\frac{l^3}{12}+\frac{(\Delta W)^2}l$, to be made small |
| Where the cuts are | at extrema, a rise or fall of at least $\lambda$ apart | at returns to a line |
| Pieces per unit of length | $\lambda^{-2}$ | order $s^{-1/6}$ |

The rate $\lambda^{-2}$ is our step: by Dunlap's Propositions 4 and 6 the best cuts away from the ends are such extrema, and their mean gap is $\lambda^2$. A mean step of $2\lambda$ in height, minus $\lambda$ for the cut, over a time $\lambda^2$, gives his $\lambda^{-1}$ back.
His problem has a renewal structure, so its constants are explicit. In ours the cost of a piece depends on its length too, and no such structure is known to us.

### What was searched

OpenAlex, arXiv, Crossref and web search, for: Potts and Mumford–Shah functionals with white noise or Brownian motion, optimal partition or segmentation of a Brownian path, penalised and truncated variation, number of change points in pure noise, crossings of empirical distribution functions, Borel law, random maps, cuts restricted to a grid.
Papers citing Dunlap and citing Creutzig, Müller-Gronbach and Ritter (2007) were listed and screened by title. What could not be opened is in [Papers to fetch](../to-fetch.md).
