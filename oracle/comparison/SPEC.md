# Specification of the comparison

*By an AI agent. No human has read this. The results are in [README.md](README.md), the code in [`rules.cpp`](rules.cpp) and [`pmden.hpp`](pmden.hpp), the driver in [`run.py`](run.py) and [`jobs.py`](jobs.py). Nothing here was chosen on the [benchmark](../benchmark/README.md).*

**Frozen on 2 January 2027.** Hash of the code: `95a180f605648d30`, printed by `python3 -c "import run; print(run.code())"`. After the freeze only errors are corrected, and each correction is listed at the end.

## Conventions

* **Interval.** A rule that needs an interval gets $[0,1]$, or $[0,\max x]$ on $[0,\infty)$, or $[\min x,\max x]$ on $\mathbb R$. Below, $[a,b]$ is this interval and $y=(x-a)/(b-a)$ is the scaled sample. Outside its bins a histogram is $0$.
* **Bins** contain their left end and not their right end. The last bin contains both. RMG, `pmden` and CART have bins that contain their right end, as in their programs.
* **Heights** are share of the sample over width, except for rules 9, 13, 19 and 20.
* **Ties between scores.** The smaller number of bins wins, or the first cut from the left, except where stated.
* **Lists of bin numbers.** Rules 2 to 4 and the reference "best equal bins" look at the same numbers $k$: all up to 2000, from there on in steps of one percent, up to $n/\log n$.

## Rules

| | Rule | Definition |
|:-:|:--|:--|
| 1 | Freedman and Diaconis | $k=\lceil (b-a)/h\rceil$ equal bins with $h=2\,\mathrm{IQR}\,n^{-1/3}$, quartiles by linear interpolation (type 7 in R). R stops at $10^6$ bins, we do not. Where two cuts are the same number in the computer, far from $0$, the bin ends at the next number. The rule fails if $\mathrm{IQR}=0$ |
| 2 | Cross-validation | least $k\left(\frac2{n-1}-\frac{n+1}{n-1}\sum_j (N_j/n)^2\right)$ |
| 3 | AIC | largest $\sum_jN_j\log\frac{kN_j}n-(k-1)$ |
| 4 | Birgé and Rozenholc | largest $\sum_jN_j\log\frac{kN_j}n-(k-1)-\log^{2.5}k$ |
| 5 | Spline picks the number | $q$: the continuous and piecewise linear function on $\lceil n^{1/4}\rceil$ equal cells with the least $\int q^2-\frac2n\sum_iq(y_i)$. $k$: closest to $q$, that is least $k\sum_jp_j(p_j-2\int_{I_j}q)$ with $p_j=N_j/n$, over whole numbers from $n^{1/3}/\log n$ to $n^{1/3}\log n$ |
| 6 | RMG, free bins | the program `histogram` 0.0-25 for R with `type="irregular"` and defaults: penalty B, cuts at the data, greedy search down to $\max(100,n^{1/3})$ bins, then the best bins among those cuts. This includes that cuts lie $10^{-7}$ of the range after an observation, and the first one halfway between the two smallest. There is no least width |
| 7 | RMG, equal or free | the same program with `type="combined"`. Up to 1000 equal bins, and equal bins win ties |
| 8 | Bayesian blocks | `bayesian_blocks(fitness='events', p0=0.05)` of astropy 8.0.3: cuts halfway between observations, price $4-\log(73.53\,p_0n^{-0.478})$ per block. Not run for $n>2\cdot10^5$, as the time grows like $n^2$ |
| 9 | Random irregular histogram | `RIH` of AutoHist.jl with defaults: $a=5$, uniform prior on the number of bins, grid of $\min(n,\lceil4n/\log^2n\rceil)$ equal cells, greedy search down to $\max(500,\lceil n^{1/3}\rceil)$ cells, then the partition with the largest posterior. Heights $\frac{N_j+a\lvert I_j\rvert}{(n+a)\lvert I_j\rvert}$ with lengths in units of $[a,b]$ |
| 10 | Least width, AIC's price | largest $\sum_jN_j\log\frac{N_j}{n\lvert I_j\rvert}-k$ over all partitions of $[0,1]$ for $y$ into bins of width at least $w$. Cuts are multiples of $w/16$. $w=0.4\,n^{-1/3}$, made larger so that $16/w$ is whole |
| 11 | Least width, spline picks | among the same partitions, for each $k$ the one with the largest $\sum_jN_j^2/\lvert I_j\rvert$, and then the $k$ whose histogram is closest to the smooth pilot of rule 17 |
| 12 | Taut string, fixed tube | the shortest path from $(a,0)$ to $(b,1)$ between $F_n-\varepsilon$ and $F_n+\varepsilon$, $\varepsilon=n^{-1/2}$. Cuts at its knots. Heights are shares of the sample: a knot on the upper bound counts the observations before it, a knot on the lower bound also the one at it |
| 13 | Taut string of Davies and Kovac | `pmden` of ftnonpar 0.1-88 with defaults: Kuiper bounds, then the tube shrinks by $0.9$ where the local test fails. The known ends $0$ and $1$ are added to the sample as two (or on $[0,\infty)$ one) observations. Heights as in the program: slope of the string at local extremes' neighbours, share of the sample at the extremes. Fails if its rounds do not end, or if observations are equal at a place where the program cannot spread them |
| 14 | CART, pruned | greedy cuts that lower the squared error of the histogram most, halfway between observations, at least 5 on each side. Cost-complexity pruning with a flat price per leaf. Price by ten-fold cross-validation of squared error: folds by a shuffle with `mt19937_64(20270102)`, candidates are geometric means of neighbouring prices, and ties go to the larger price. Prices below $\frac1{2n(b-a)}$ are not tried |
| 15 | CART, stopped | the same tree and price. Growth stops at each cut that gains no more than the price. Its running time is not comparable, since it uses the work of rule 14 |
| 16 | Pruned dyadic tree | halvings of $[0,1]$ for $y$. A cell of length $h$ may be halved if it holds at least $K\log n$ observations and $h\ge n^{-2}$, with $K=2$. The gain of a halving is $(N_1-N_2)^2/(hn^2)$ and its price $\lambda N/(hn^2)$ with $\lambda=6$. The subtree with the largest sum of gains less prices |
| 17 | Smooth pilot | pilot $q$ on $[0,1]$: the linear spline of rule 5 on $1,2,4,\dots$ cells, up to four times the largest power of two with $m^3\le n$, by leave-one-out cross-validation. On $\mathbb R$: a Gaussian kernel with bandwidths $s2^{-j}$, $j=-1,\dots,12$, $s=\mathrm{IQR}/1.349$, by leave-one-out cross-validation. On $[0,\infty)$ the kernel is reflected at $0$. The histogram is the closest one to $q$, see below |
| 18 | Average of dyadic trees | pilot: `firstEstimate` in [`pilot.hpp`](../sim/treepilot/pilot.hpp), [section 1 of its note](../notes/practical-first-estimate.md), with power $0.9$, $16$ shifts and $\theta_0=0.01$, for $y$. The histogram is the closest one to it |
| 19 | Shifted histogram | mean of 32 histograms with $2^{j/4}$ bins per unit, up to $n/\log n$, each shifted by $\frac1{32}$ of a bin, by leave-one-out cross-validation. Ends of the domain cut the outer bins off. On $\mathbb R$ the outer bins reach past the sample |
| 20 | Learned forest | `fit(y)` of [`learn.py`](../../forest/sim/learn.py) with its default `guard`, for the scaled sample |

**Closest histogram to a pilot $q$** (rules 17 and 18): the least $\sum_jp_j(p_j-2\int_{I_j}q)/\lvert I_j\rvert$, where $p_j$ is the share of the sample. Cuts are 4096 equal steps (on open domains with a kernel: steps of equal mass), and 4096 points that share the variation of $q$ equally. On $[0,\infty)$ and $\mathbb R$ with the kernel, outer bins may be left out.

**Kernel pilots are rounded.** Each observation goes to a cell of $\frac1{64}$ bandwidth for $n\le2000$ and $\frac1{16}$ above.

**References.** *Best partition for the sample* (101): the same sum with the true $f$ for $q$, over all partitions with cuts among about 64 points per natural length, about 4000 at least and 200000 at most. For $n\ge1000$ no bin longer than 20 natural lengths is tried. *Best equal bins* (102): the number in the list with the least loss, $F$ by interpolation between 24000 points.

**The constants of ours** at half and double: rule 10 $w$ and price, rule 11 $w$, rule 12 $\varepsilon$, rule 16 $\lambda$ and $K$, rule 18 shifts and $\theta_0$. Its power is run at $0.45$ and at $1$, the largest that makes sense. All at $n=10^3$ and $10^4$.

## Samples

* **Number.** $400,400,100,24,10$ at $n=10^2,10^3,10^4,10^5,10^6$. For `trap` at $n$ between these: 400 below 4000, 100 below 40000, 24 below 400000. `equal-choice`: 4000 at $n=10^3,10^4$ and 1000 at $10^5$, rules 2 to 5 and reference 102. Constants at half and double, and the default beside them: 100 and 25, the first of the same samples.
* **New densities.** 40 on $[0,1]$, 30 on $[0,\infty)$ and 30 on $\mathbb R$, in `new.json`, made by [`new.py`](new.py): `drawn(d, k, seed)` with $k=2,4,7,12$ in turn and seeds from 101 on, which the benchmark does not use. $400,400,100,24$ samples at $n=10^2,\dots,10^5$, all rules, once.
* **Changes against the plan.** The plan had 40 samples at $10^5$, and 4000 for `equal-choice` there. By the times of step 1 that is about 16 hours, and the plan says that samples at $n\ge10^5$ are cut first.
* **Seed.** `[10001, h, n, i]` for sample number $i=0,1,\dots$, where $h$ is made of the first 8 bytes of the SHA-256 of the parts of the density. So the two entries of `domain` with the same density and different domains have the same samples.
* **Loss** is exact: $\int f^2+\sum_j(H_j^2\lvert I_j\rvert-2H_jP_j)$ with the true $P_j$.
* **Failure.** A rule fails if it gives no histogram, if its edges do not increase, if a height is negative or not finite, if its program stops with an error, or if it needs more than 60 seconds at $n\le10^5$. It then gets the loss of one bin on its interval.
* **Hash.** Each file of results holds a hash of all code that decides a loss. [`summary.py`](summary.py) refuses files with another hash, and stops if a run is missing or has the wrong number of samples.
* **Time** is measured while four processes run on four cores. It is a rough guide.

## Reporting

* $Q$ is the mean loss over $V_n$. For the uniform density it is $n$ times the mean loss. For the other 18 piecewise constant densities $V_n>0$ and $Q$ is defined, and $n$ times the loss is also listed.
* A **series** is the set of rows of a problem with role `series` and one name. In `composite` all rows are one series. Its $Q$ is the geometric mean. The $Q$ of a **problem** is the mean over its series, and the worst density is given beside it. Controls and near misses are listed and enter no mean. The uniform density enters no mean either, also not in the series *blocks* of `flat`.
* **Heavy tails of the loss.** Some rules make a very narrow bin in rare samples, and then the mean is ruled by these. So the median of the loss is given beside the mean, and means with a standard error above 20 percent are marked. Verdicts use the mean. For rule 6, where such samples are so rare that the standard error cannot be trusted, the verdict by medians is taken as well. If the two differ, the verdict is *not clear*.
* **Pairs.** For `domain` the loss of each sample is kept, so that the two domains can be compared on the same samples.
* **Regret** of a rule at a problem and $n$: its $Q$ over the least $Q$ of rules 1 to 18. `trap` is left out, since its members enter no mean, and so is the uniform density. **Advice**: the rule with the least largest regret over all problems and $n=10^3,10^4,10^5$.

## How the predictions are judged

All at $n=10^5$ unless stated. $L_r$ is the mean loss of rule $r$. Ratios over several densities are geometric means. A verdict is *not clear* if the threshold is within two standard errors of the ratio, on the logarithmic scale and with the covariances between the rules. Where a threshold $1+t$ decides, we also give the verdict at $1+\frac t2$ and $1+2t$.

| | Ratio or comparison | Densities | Held if |
|:-:|:--|:--|:--|
| 1 | $L_2/E_n^{\min}$, and $L_3/E_n^{\min}$ | series *u, round peak* and *u, sharp peak*; `spike-rho0.45` and `exp-rho0.45` | the first is below $1.15$ and the second above $1.5$ |
| 2 | $L_r/L_{17}$ for $r=1,\dots,5$ | `bump-F10` | all are above $1$ |
| 3 | $L_{17}/V_n$ | `ramp-s18`, `curved-s18`, `square` | at most $0.6$ |
| 4 | $Q$ of rule 6 at $n=10^5$ over the one at $10^3$ | `ramp-s2.4`, `-s4.8`, `-s9.6`, `-s18` | above $1$ |
| 5 | $Q$ of rule 12 at 16 turns over the one at 2 turns | `updown`, and `wave` | above $1$ in both |
| 6 | $L_{18}/L_{17}$ | `ripple-w1`, `-w1.8`; `train-w1`, `-w1.4`, `-w2` | below $1$ in both families |
| 7 | $L_{18}/L_{17}$; at $n=10^3$ $L_6/L_{17}$ and $L_6/L_{18}$ | the series *on a line* | all are below $1$ |
| 8 | $L_{15}/L_{14}$ at $n=10^4$ | `first-cut-bump-r0.05`, `-r0.1`, `first-cut-ripple-r0.06`, `-r0.1` | at least $1.3$ |
| 9 | $Q$ of rule 10 in `flat-rise` over the one in `flat-tilted` | $q=0.5,0.75,0.9$ | above $1$ |
| 10 | worst $L_{12}$ over worst $L_{17}$ | the five `trap-stairs` | below $1$ |
| 11 | $Q$ of rules 1 to 5 | `pole-end` with $\beta\ge\frac14$ | all are at least $2$ |
| 12 | $Q$ of rules 1 to 5 | `tails-H` and `tails-R`: `exponential` and `a1` | it grows, for each rule. Heavier tails are shown beside it, with the loss over $\int f^2$. They do not count, since a rule that has lost everything has $Q=\int f^2/V_n$, which says nothing about the rule |
| 13 | $L_{20}$ over the least $L_r$, $r\le18$ | `ramp-s18` and `curved-s18`; the densities of row 6 | below $1$ for the first, above $1$ for the second. The best rule is taken for each density by its estimated mean. This makes it look slightly too good, which helps the second part and hurts the first |

## Checks made before the freeze

All on densities outside the benchmark, with [`check.py`](check.py).

| Rules | Against | Cases | Result |
|:--|:--|--:|:--|
| 6, 7 | `histogram` 0.0-25 in R, up to $n=10^4$ | 80 each | same edges and heights |
| 8 | astropy 8.0.3 | 80 | same edges |
| 13 | `pmden` in R, for the sample and with $0$ and $1$ added | 120 | same edges and heights |
| 9 | slow version in Python. That one reproduces the example in the documentation of AutoHist.jl, with another prior and grid | 24 | same |
| 1 to 5, 10, 11, 14 to 16, 19 | slow versions in Python, written from the definitions above | 12 or 24 each | same |
| 12 | its definition: inside the tube, and bent the right way at each contact | 24 | holds |
| 17 | the exact pilot without rounding: no partition on a coarse grid is closer to it by more than 5 percent of the unit | 24 | holds |
| 101, 102 | slow versions | 24 each | same |
| 6, 7, 18, 101 | the table in [practical-first-estimate](../notes/practical-first-estimate.md), other code and samples, $n=10^3,10^4$ | 32 means | 30 agree within three standard errors. Two cannot be compared: RMG with free bins, where the package makes very narrow bins that the older code excluded |

**Not checked.** Rule 20 is the program of the forests itself. `rpart` fits regressions, and its trees are not histograms, so rule 14 has no original.

**The review.** A second AI agent read the code and this text before the freeze, and wrote its own tests. It compared rules 6, 7 and 13 with R at $n=10^4$ and $10^5$, rule 9 with its own version of the Julia source up to $10^5$, rules 14 and 15 up to $n=12000$, and rule 19 on all three domains. It found eight errors, which are corrected: RMG's greedy search differed from the package for observations closer than $10^{-7}$ of the range, rule 9 stopped its search over the number of bins too early, rule 1 gave up above $10^{15}$ bins, the best partition was limited too much at $n=100$, and four in summaries and text.

**Densities seen before the freeze.** Five densities of the benchmark were used in tests by mistake or habit, with other samples. All rules were run on $f=\frac12+x$ (`jumps-none`) and on the uniform density, and, for speed tests and the driver, on the normal (`unb-normal`). Our older notes had used these three in many tests as well. The reviewer ran rule 9 on `like-city`, and rules 14 and 15 on `pole-end-0.45`. No setting was changed because of any of these runs. The corrections came from comparisons with the original programs.

**Known failures.** On log tails some observations lie at the largest quantile the benchmark uses, $e^{700}$. There rule 13 gives nothing and RMG's shift of the cuts is larger than all other observations. We keep this, as the original programs do no better.

## Corrections after the freeze

The code of the rules and its hash are unchanged.

**The integral of $f^2$ had seven digits.** `run.py` took it from `numbers.tsv`, where it is rounded. So all losses of a density were off by one and the same number, at most $5\cdot10^{-7}\int f^2$. This was found after the runs of rounds 1 and 2, since a mean loss was negative. [`f2.py`](f2.py) computes the integral with all digits, as it was used for $V_n$, and [`summary.py`](summary.py) adds the difference to each loss. No run was repeated, and the files of `run.py` still have the old losses. After the correction no loss is below $-2\cdot10^{-15}\int f^2$. The number was more than 1 percent of $V_n$ in 43 of 2225 pairs of density and $n$, all with very small $V_n$: the pairs of `trap`, `curved` and `ramp` at small $s_n$, and some piecewise constant densities. The new densities had all digits from the start.

**The reference "best partition" (101) is somewhat too high.** It was found in part 1b at $n=10^4$, where rule 18 beat it at 5 of 340 densities, by up to 2.7 percent. The search is exact on its grid of cuts, but the grid of 64 points per natural length is too coarse, since the best cuts follow the noise at a smaller scale. [`reference_grid.py`](reference_grid.py) refines the grid on the same samples (**Simulation**, few samples):

| Density | $n$ | Samples | $Q$ on our grid | twice as fine | 4 times | 8 times |
|:--|--:|--:|--:|--:|--:|--:|
| `ramp-s18` | $10^3$ | 40 | 0.244 | 0.238 | 0.235 | 0.234 |
| `ramp-s18` | $10^4$ | 20 | 0.252 | 0.244 | 0.238 | 0.235 |
| `updown-t0` | $10^4$ | 20 | 0.260 | 0.251 | 0.246 | 0.243 |
| `ramp-s18` | $10^5$ | 4 | 0.348 | 0.343 | 0.334 | 0.330 |

The true value is lower still, since the last steps are not small. So column 101 is an upper bound for the best partition, by these runs 4 to 7 percent or more above it. No rule, prediction, regret or advice uses it.
