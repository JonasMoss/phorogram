# All rules for choosing bins on the same samples

*Written by an AI agent. No human has read this. Everything here is **Simulation**, unless marked otherwise. Runs of 2 January 2027 on the [benchmark](../benchmark/README.md), version 1.0.1. The settings were [frozen](SPEC.md) before the first run, and so were the predictions. The literature has not been searched for earlier comparisons, so nothing here is claimed to be new.*

## The answer

Twenty rules got the same samples from 566 densities, and then from 100 new ones.

![Loss of each rule in each problem.](table.svg)

*$Q$, the mean loss over the least mean loss of bins fixed before the data, with $f$ known. Blue: the rule beats everybody who must fix the bins in advance. Rows are problems of the benchmark, sorted by the first column at $n=10^5$. Numbers in [`problems.tsv`](results/problems.tsv), each density in `results/1a.tsv` to `2e.tsv`, code in [`figure.py`](figure.py).*

* **The average of dyadic trees is the best histogram in most problems.** It picks the partition closest to an average of pruned dyadic trees. It has the least $Q$ of the 18 rules that give one histogram in 13, 15 and 14 of 20 problems at $n=10^3,10^4,10^5$.
* **It fails completely at heavy tails**, like every rule here that cuts the range of the sample into equal cells or halves. One far observation makes the cells too wide. There the taut string with a fixed tube is best, with $Q\approx1.2$.
* **No rule is good everywhere.** The rule we had fixed in advance for giving advice, least largest regret, picks Bayesian blocks. On the new densities that was poor advice ([below](#the-advice)).
* **Two popular defaults do poorly.** Pruned CART has $Q$ between 2 and 5 in nearly all problems, so it loses to good bins fixed in advance. The rule of Freedman and Diaconis has far too few bins at narrow features.
* **Two of our own rules are among the worst:** the least width with AIC's price, and the spline that picks the number of bins.
* **Eight of our 13 predictions failed or could not be judged, in whole or in part** ([below](#the-predictions)).

**What to use.** On a bounded interval, or with light tails: the average of trees. With heavy tails: the taut string with tube $n^{-1/2}$. We saw this only after the runs. The new densities, which have light tails, agree with the first half. The second half has had no fresh test.

## The unit

For a density $f$, a rule and a sample size $n$ let
$$
Q=\frac{\text{mean loss of the rule}}{V_n},\qquad V_n=\text{least mean loss of bins fixed before the data}.
$$
The loss is $\int(\hat f-f)^2$. $V_n$ is in the benchmark for each density, and exact up to about $10^{-3}$. For the uniform density $V_n=0$, and $Q$ means $n$ times the loss.

Within a series of densities we take the geometric mean of $Q$, and for a problem the mean over its series. Controls and near misses enter no mean.

## The rules

Two references know $f$: the best partition for the sample, and the best number of equal bins for the sample. The other twenty see the sample only. Exact definitions are in [SPEC.md](SPEC.md#rules).

| | Rule | Settings | Theorem or source |
|:-:|:--|:--|:--|
| | **Equal bins** | | |
| 1 | Freedman and Diaconis | width $2\,\mathrm{IQR}\,n^{-1/3}$ | a common default in software |
| 2 | Cross-validation | leave one out, squared error | [Theorem 6.2](../survey.md#equal-bins-aic-and-hindsight) |
| 3 | AIC | likelihood | [Theorem 6.1](../survey.md#equal-bins-aic-and-hindsight) |
| 4 | Birgé and Rozenholc | as published | the standard penalty |
| 5 | Spline picks the number | as in the theorem | [`spline_count`](../lean/Survey/SplineCount.lean) |
| | **The fit picks** | | |
| 6 | Rozenholc, Mildenberger and Gather (RMG), free bins | as published | |
| 7 | RMG, the better of equal and free | as published | the default of their package |
| 8 | Bayesian blocks | default prior | common in astronomy |
| 9 | Random irregular histogram | as published | [Simensen, Christensen and Hjort](https://arxiv.org/abs/2505.22034) |
| 10 | Least width with AIC's price | $w=0.4\,n^{-1/3}$, price $2$ | [Theorem 5.1](../survey.md#a-least-width) |
| 11 | Least width with corrected AIC | same $w$, number of bins [by the spline](../entries/bin-number.md#one-score-for-every-width) | F11 in [THREADS.md](../../THREADS.md) |
| | **A price on turns** | | |
| 12 | Taut string, fixed tube | $\varepsilon=n^{-1/2}$ | [Theorem 5.5](../survey.md#a-price-on-turns-the-taut-string) |
| 13 | Taut string of Davies and Kovac | program `pmden` | the tube comes from the sample |
| | **Trees** | | |
| 14 | CART, grown and pruned | at least 5 observations per leaf, price by ten-fold cross-validation | |
| 15 | CART, stopped | the same, but growth stops at the first cut that gains less than the price | |
| 16 | Pruned dyadic tree | $\lambda=6$, $K=2$ | [Theorem 8.2](../survey.md#a-simple-rule), with far smaller constants |
| | **A pilot picks** | | |
| 17 | Smooth pilot | spline on $[0,1]$, Gaussian kernel on $[0,\infty)$ and $\mathbb R$, both by cross-validation | [Theorem 4.2](../survey.md#4-a-pilot-picks) |
| 18 | Average of dyadic trees | power $0.9$, $16$ shifts | [the pilot for jumps](../notes/practical-first-estimate.md) |
| | **Averages of histograms** | | |
| 19 | Shifted histogram | width by cross-validation | |
| 20 | Learned forest | default of [`learn.py`](../../forest/sim/learn.py) | [forests](../../forest/README.md) |

Rules 19 and 20 give many small steps and are no candidates for the advice.

**Samples.** $400,400,100,24,10$ per density at $n=10^2,10^3,10^4,10^5,10^6$. Only seven problems are run at $10^6$. The 56 densities of `trap` change with $n$ and are run at their own $n$. On $[0,\infty)$ and $\mathbb R$ a rule that needs an interval gets the range of the sample.

## What the factors show

![Loss against the factor of each problem.](factors.svg)

*One series of each problem at $n=10^5$, $Q$ on a logarithmic scale. Three grey curves leave the top of their panel.*

* **Narrow features defeat the smooth pilot on $[0,1]$.** Its spline has at most about $4n^{1/3}$ equal cells. At a bump with $F=10$ it has $Q=43$ at $n=10^5$, where cross-validation has $8.4$ and the average of trees $0.50$. The same happens at jumps, blocks and poles.
* **Without narrow features both pilots come close to the best partition.** At the straight lines with the three steepest slopes all three curves nearly meet, as [Theorem 4.2](../survey.md#4-a-pilot-picks) says for large $n$.
* **Few natural lengths are hard.** At the smallest slopes one bin is nearly best, and most rules pay for cuts that they do not need.
* **Knowing the domain matters for the smooth pilot**, and little for other histograms. In `domain`, with the same samples, the loss of the smooth pilot is 5 times as large at $n=10^5$ if the rule is not told where $f$ begins. For the shifted histogram the factor is also 5, for the average of trees $1.06$.
* **The uniform density.** At $n=10^5$, RMG with free bins, Bayesian blocks, the random irregular histogram and the dyadic tree gave one bin in each of the 24 samples. For the average of trees $n$ times the loss is $0.10$, for cross-validation $4.0$, for the least width with AIC's price $186$.

## The predictions

They were written before any rule was run. Ratios and standard errors, also at other thresholds, are in [`verdicts.txt`](results/verdicts.txt), the exact criteria in [SPEC.md](SPEC.md#how-the-predictions-are-judged). All are at $n=10^5$ unless stated.

| | Problem | We expected | Verdict | What happened |
|:-:|:--|:--|:--|:--|
| 1 | `equal-choice` | cross-validation is close to the best fixed number, AIC is not at $\rho=0.45$ | **held** | 12 percent above it, and 2.4 times it. The first would fail at a threshold of 7 percent |
| 2 | `equal-vs-free` | the smooth pilot beats rules 1 to 5 at the bump with $F=10$ | **failed** | rules 2 to 4 have about a fifth of its loss. Free bins do win there, but with other rules: $0.50$ for the average of trees |
| 3 | `onset` | the smooth pilot has $Q\le0.6$ at the largest $s_n$ | **held** | $0.30$ |
| 4 | `onset` | RMG with free bins falls behind as $n$ grows | **not clear** | up by a factor $1.23$ from $n=10^3$, standard error 10 percent. By medians $1.63$ |
| 5 | `turns` | the taut string loses with each turn | **held** | 2 and 3.3 times as large at 16 turns as at 2 |
| 6 | `hidden` | the average of trees beats the smooth pilot at the narrowest ripples | **failed** | it loses by 30 and 47 percent |
| 7 | `jumps` | the average of trees beats the smooth pilot, RMG beats both at $n=10^3$ | first **held**, second **failed** | a third of the loss. RMG has $1.8$ times the loss of each |
| 8 | `first-cut` | stopped CART misses the bump at $n=10^4$, pruned CART does not | **failed** | the two are equal, since both miss it |
| 9 | `flat` | the extra loss of a least width grows with the flat mass | **failed** | the flat pieces cost 13 percent less than the control |
| 10 | `trap` | the taut string beats the smooth pilot at `stairs` | **failed** | 17 percent worse |
| 11 | `poles` | every rule with equal bins has $Q\ge2$ at $\beta\ge\frac14$ | **held** | the least is $2.2$ |
| 12 | `tails` | equal bins on the range of the sample fail at heavy tails | **held** for rules 2 to 5, **not clear** for 1 | rule 1 takes its width from the quartiles, and its loss does not change |
| 13 | `onset`, `hidden` | the forest beats all single histograms on smooth densities and loses at narrow ripples | **held** | half the loss of the best, and $1.45$ times it |

Two remarks made after the runs. Prediction 8 comes true at $n=10^5$: there stopping costs four times as much as pruning at the same four densities. And in 6 the order changes with $n$: at $10^4$ and at $10^6$ the average of trees is ahead at all five densities.

## The advice

The *regret* of a rule at a problem is its $Q$ over the least $Q$ of rules 1 to 18. The plan was to recommend the rule whose largest regret is least, over 20 problems and $n=10^3,10^4,10^5$, and then to test it on 100 new densities from the law behind [`drawn`](../benchmark/cards/natural.md). The choice was committed before the new densities were run.

| Rule | Largest regret, benchmark | where | the same without `tails` (seen afterwards) | Largest regret, new densities |
|:--|--:|:--|--:|--:|
| Bayesian blocks | **9.6** | `domain` | 9.6 | 8.1 |
| Taut string, fixed tube | 9.8 | `first-cut` | 9.8 | 3.3 |
| CART, pruned | 12 | `equal-choice` | 12 | 13 |
| Taut string, `pmden` | 26 | `tails` | 10 | 2.5 |
| Smooth pilot | 31 | `place` | 31 | 1.6 |
| Pruned dyadic tree | 300 | `tails` | 5.0 | 4.5 |
| RMG, equal or free | 365 | `tails` | 6.0 | 7.0 |
| Average of trees | 973 | `tails` | **2.5** | **1.0** |

*The new densities count as three problems, one for each domain. All rules: [`advice.txt`](results/advice.txt) and [`advice-new.txt`](results/advice-new.txt).*

* **The criterion chose Bayesian blocks, and this does not hold up as advice.** It has $Q\approx3$ nearly everywhere, so it is never terrible and never good. On the new densities its loss is 8 times that of the best rule at $n=10^5$. Its lead over the taut string, $9.6$ to $9.8$, also means nothing at our precision.
* **One problem decides.** Without `tails` the average of trees has the least largest regret by a factor of two. This was seen after the runs, so it is not a test.
* **The new densities are a fair test of that, but an easy one.** The average of trees has the least loss of the 18 rules at 99 of 100 densities, at $n=10^4$ and at $10^5$. At $n=10^3$ it is 74, and at $10^2$ the smooth pilot is best at 71. These densities are mixtures of a few curves with light tails. They have no heavy tails and no hidden features.

Geometric means of $Q$ over the 100 new densities:

| Rule | $n=10^2$ | $10^3$ | $10^4$ | $10^5$ | worst density at $10^5$ |
|:--|--:|--:|--:|--:|--:|
| Average of trees | 1.52 | 0.70 | 0.46 | 0.40 | 0.47 |
| Smooth pilot | 1.40 | 0.85 | 0.63 | 0.51 | 1.4 |
| Taut string, `pmden` | 2.27 | 1.50 | 1.14 | 0.97 | 1.2 |
| Taut string, fixed tube | 2.29 | 1.90 | 1.49 | 1.21 | 2.6 |
| Cross-validation | 2.25 | 1.99 | 1.73 | 1.59 | 3.8 |
| Pruned dyadic tree | 2.42 | 1.98 | 1.82 | 1.76 | 1.9 |
| RMG, equal or free | 6.30 | 2.54 | 2.18 | 2.03 | 4.9 |
| Bayesian blocks | 2.51 | 2.61 | 2.90 | 3.15 | 3.7 |
| CART, pruned | 3.23 | 3.83 | 4.27 | 4.65 | 6.4 |
| Freedman and Diaconis | 3.19 | 5.19 | 7.22 | 9.08 | 560 |
| *Shifted histogram* | 1.30 | 0.71 | 0.46 | 0.33 | 1.0 |
| *Learned forest* | 1.79 | 1.39 | 0.95 | 0.82 | 140 |

## The constants of our rules

Each constant was also run at half and at double its value, at $n=10^3$ and $10^4$ (`results/va.tsv`, `vb.tsv`). These runs chose nothing.

* **The average of trees hardly depends on them.** At half and double the shifts and $\theta_0$, and at power $1$, the median change is at most 2 percent. At power $0.45$ it loses 16 percent at $n=10^3$.
* **The taut string would like a narrower tube.** At half the tube the median loss is 4 percent lower at $n=10^3$ and 17 percent lower at $10^4$.
* **The pruned dyadic tree sits near its best price.** Half of $\lambda$ costs 23 and 70 percent, double costs 29. $K$ does not matter.
* **The least width with AIC's price stays poor.** No change of one constant lowers its median loss by more than 5 percent.

## Times and failures

* **Time.** At $n=10^5$ on $[0,1]$ Bayesian blocks take 4 seconds and the average of trees $0.9$. All others take less than $0.2$.
* **Failures.** Only `pmden` failed, and only at tails $x^{-p}$ with $p\le2$ and at a logarithmic tail (also inside one mixture). There it failed in nearly all samples from $n=10^4$ on, and got the loss of one bin.
* **Large errors.** Some rules make a very narrow bin in rare samples, above all RMG with free bins for $n\le10^3$. Then the mean is ruled by these samples. Medians are in the `.npz` files.

## What favours us

* The loss is squared error. RMG, AIC, Birgé and Rozenholc, Bayesian blocks and the random histogram are made for likelihood.
* On $[0,1]$ every rule is told the domain.
* The constants of our rules come from earlier simulations with similar shapes, such as $\frac12+x$ with a bump or with jumps.
* We also made the benchmark. It covers the ground where this project has theorems.

## Two flaws found on the way

Both are described in [SPEC.md](SPEC.md#corrections-after-the-freeze).

* The integral of $f^2$ was rounded to seven digits. The summaries correct for it, and no verdict changed.
* The column "best partition" is 4 to 7 percent too high or more, since its grid of cuts is too coarse. No verdict, regret or advice uses it.

## Open

* **A tree that survives heavy tails.** The average of trees halves the range of the sample. Halving a transformed scale, or sets of equal probability, might repair this. Nothing has been tried.
* **The random irregular histogram, RMG and Bayesian blocks under their own loss.** All of this is squared error.

## Files

[`run.py`](run.py) and [`jobs.py`](jobs.py) make the losses, [`modal_app.py`](modal_app.py) does the same on Modal, [`f2.py`](f2.py) and [`summary.py`](summary.py) make `results/`, [`judge.py`](judge.py) the verdicts and [`advice.py`](advice.py) the regrets. The loss of every rule on every sample is not in Git, and the seeds give it back. That takes about 12 hours on four cores by our estimate, or under an hour on Modal.

On Modal: `pip install "modal[api-proxy-support]==1.7.1"`, with `MODAL_TOKEN_ID` and `MODAL_TOKEN_SECRET` in the environment, and `MODAL_IMAGE_BUILDER_VERSION=2025.06` if the workspace has an older default. In a cloud session the hosts `api.modal.com` and `input-plane.us-east.modal.com` must be allowed, and no network secret may be stored for the first. Before the runs, five files were made both there and here, and all losses agreed to $10^{-9}$.
