# All rules on the same samples

*Plan for F1 of 2 January 2027, by an AI agent. Approved on 2 January 2027. The settings are frozen in [SPEC.md](SPEC.md), and the runs on the [benchmark](../benchmark/README.md), version 1.0.1, are in progress. When the study is done, its results replace this text.*

## The question

Give the same samples to every rule for choosing bins. How large is the squared error of each, for which densities, and from which $n$ on do our limit theorems describe it?

Three things should come out:

1. **One table**: problems by rules, at each sample size.
2. **A test of the predictions** that the benchmark's cards make. They were written before any rule was run.
3. **Advice**: one rule to use when nothing is known about $f$, tested on new densities.

## The unit

For a density $f$, a rule and a sample size $n$ let
$$
Q=\frac{\text{mean loss of the rule}}{V_n},\qquad V_n=\text{least mean loss of bins fixed before the data}.
$$
$V_n$ is in the benchmark for each density. It is exact up to about $10^{-3}$, so the unit adds no noise. **$Q<1$ means that the rule beats everybody who has to fix the bins in advance, even with $f$ known.**

For a density in $H^1[0,1]$ that is not uniform the theorems give these limits:

| Rule | Limit of $Q$ | Status |
|:--|--:|:--|
| Best partition for the sample, and rules with a good pilot | $0.27$ | **Lean**, except the number, which is **Simulation** |
| Taut string, if $f$ is piecewise monotone | $0.80$ | **Lean** |
| Best equal bins, and cross-validation | $F$, the [price of equal widths](../benchmark/README.md#numbers-from-the-natural-length) | **Lean** |
| AIC for equal bins | $F\,\frac{2\rho+\rho^{-2}}3$ | **Conjecture** |
| Pruned dyadic tree | bounded | **Lean**, for larger constants than ours |

For the uniform density $V_n=0$, and for other piecewise constant densities $V_n$ has order $\frac1n$. There we report $n$ times the loss.

## The rules

Two references know $f$: the best partition for the sample, and the best number of equal bins for the sample. The other twenty see the sample only.

| | Rule | Settings | Why it is here |
|:-:|:--|:--|:--|
| | **Equal bins** | | |
| 1 | Freedman and Diaconis | width $2\,\mathrm{IQR}\,n^{-1/3}$ | a common default in software |
| 2 | Cross-validation | leave one out, squared error | [Theorem 6.2](../survey.md#equal-bins-aic-and-hindsight) |
| 3 | AIC | likelihood | [Theorem 6.1](../survey.md#equal-bins-aic-and-hindsight) |
| 4 | Birgé and Rozenholc | as published | the standard penalty |
| 5 | Spline picks the number | as in the theorem | [`spline_count`](../lean/Survey/SplineCount.lean) |
| | **The fit picks** | | |
| 6 | Rozenholc, Mildenberger and Gather (RMG), free bins | as published | the standard for free bins |
| 7 | RMG, the better of equal and free | as published | the default of their package |
| 8 | Bayesian blocks | default prior | common in astronomy |
| 9 | Random irregular histogram of [Simensen, Christensen and Hjort](https://arxiv.org/abs/2505.22034) | as published | the newest rival |
| 10 | Least width with AIC's price | $w=0.4\,n^{-1/3}$, price $2$ | [Theorem 5.1](../survey.md#a-least-width) |
| 11 | Least width with corrected AIC | same $w$, number of bins [by the spline](../entries/bin-number.md#one-score-for-every-width) | F11 |
| | **A price on turns** | | |
| 12 | Taut string, fixed tube | $\varepsilon=n^{-1/2}$ | [Theorem 5.5](../survey.md#a-price-on-turns-the-taut-string) |
| 13 | Taut string of Davies and Kovac | program `pmden` | the tube comes from the sample |
| | **Trees** | | |
| 14 | CART, grown and pruned | at least 5 observations per leaf, price by ten-fold cross-validation | what people use |
| 15 | CART, stopped | the same tree and price, but growth stops at the first cut that gains less | cards `first-cut` and `turns` |
| 16 | Pruned dyadic tree | $\lambda=6$, $K=2$ | [Theorem 8.2](../survey.md#a-simple-rule), with far smaller constants |
| | **A pilot picks** | | |
| 17 | Smooth pilot | spline on $[0,1]$, Gaussian kernel on $[0,\infty)$ and $\mathbb R$, both by cross-validation | [Theorem 4.2](../survey.md#4-a-pilot-picks) |
| 18 | Average of dyadic trees | power $0.9$, $16$ shifts | [the pilot for jumps](../notes/practical-first-estimate.md) |
| | **Averages of histograms** | | |
| 19 | Shifted histogram | width by cross-validation | the usual average |
| 20 | Learned forest | default of [`learn.py`](../../forest/sim/learn.py) | [forests](../../forest/README.md) |

Rules 19 and 20 give many small steps and have a better rate on smooth densities. They are shown apart from the rest.

* **Where the settings come from.** Others' rules keep their published defaults. Ours have the values that our notes used before the benchmark existed. Nothing is changed after the first run.
* **How much they matter.** Each constant of ours in rules 10 to 12, 16 and 18 is also run at half and at double its value, at $n=10^3$ and $10^4$. These runs are reported and not used to choose.
* **One ticket each.** We have many more pilots and slopes. Entering them all would help us only by luck.
* **Left out.** The essential histogram, since it aims at the fewest bins and not at the loss. Other fits with our own rules, such as the string as a pilot, slopes from cosines, and budgets.

## Samples

| $n$ | Samples per density | Densities |
|--:|--:|:--|
| $10^2$ | 400 | all |
| $10^3$ | 400 | all |
| $10^4$ | 100 | all |
| $10^5$ | 24 | all |
| $10^6$ | 10 | the problems whose cards need it: `onset`, `turns`, `hidden`, `place`, `poles`, `roughness`, `tails` |

* In earlier runs the loss varied between samples by about 45, 30, 19 and 14 percent at $n=10^3,\dots,10^6$. So the mean loss of one rule has a standard error of 2 to 5 percent. A mean over a series of five is about twice as good, and so is a comparison of two rules that err together.
* The 56 densities of `trap` change with $n$ and are run at their own $n$ only.
* `equal-choice` asks for differences of a few percent. It gets 4000 samples at $n=10^3,10^4$ and 1000 at $10^5$, for rules 2 to 5 only.
* The seed is made from the version, the density, $n$ and the number of the sample. So every rule sees the same samples on every machine.

**Round 1** is $[0,1]$: 340 densities and `trap`. **Round 2** is $[0,\infty)$ and $\mathbb R$: 170 densities. There a rule that needs an interval gets the range of the sample, with left end $0$ on $[0,\infty)$. The cards predict that this fails for heavy tails. `domain` is run in all three tracks.

## How we report

* **Means.** Within a series, the geometric mean of $Q$. For a problem, the mean over its series and the worst density. Never a mean over the whole set.
* **The main figure.** Problems in rows, rules in columns, the colour is $Q$, one panel per $n$. All densities are in a table beside it.
* **One picture per problem**, with $Q$ against the factor of its card.
* **Also:** number of bins, running time, and failures. A rule that fails or needs more than a minute up to $n=10^5$ gets the loss of one bin for that sample, and the failures are counted. On $\mathbb R$ that bin is the range of the sample.
* **Errors.** Standard errors of each mean, and the covariances between rules, so that any two can be compared.

## Predictions

These are fixed now. Each is judged as *held*, *failed* or *not clear at this precision*. If a threshold decides, we also give the answer at half and at double its distance from $1$.

| | Problem | We expect | It fails if |
|:-:|:--|:--|:--|
| 1 | `equal-choice` | cross-validation is close to the best fixed number. AIC is not at $\rho=0.45$ | at $n=10^5$ cross-validation is more than 15 percent above $E_n^{\min}$ in arm 1, or AIC less than 50 percent above at $\rho=0.45$ |
| 2 | `equal-vs-free` | free bins win at large $F$ | at $n=10^5$ one of rules 1 to 5 beats the smooth pilot at the bump with $F=10$ |
| 3 | `onset` | pilots pay at small $s_n$ and win at large $s_n$ | at $n=10^5$ the smooth pilot has $Q>0.6$ at the largest $s_n$ |
| 4 | `onset` | RMG with free bins falls behind slowly as $n$ grows | its $Q$ does not grow from $n=10^3$ to $10^5$ on `ramp`, over the four largest $s_n$ |
| 5 | `turns` | the taut string loses with each turn | at $n=10^5$ its $Q$ is not larger at 16 turns than at 2, in either family |
| 6 | `hidden` | at $w\le2$ and $n=10^5$ the average of trees beats the smooth pilot | it does not |
| 7 | `jumps` | the average of trees beats the smooth pilot, RMG beats both at $n=10^3$ | on the lines with jumps one of the two comparisons goes the other way, the first at $n=10^5$ |
| 8 | `first-cut` | stopped CART misses the bump at $n=10^4$ and small $r$, pruned CART does not | stopping costs less than 30 percent more than pruning at $r\le0.1$ |
| 9 | `flat` | the extra loss of a least width grows with the flat mass $q$ | at $n=10^5$ rule 10 does not lose more in `rise` than in the control `tilted`, which has the same $F$ and no flat pieces |
| 10 | `trap` | the taut string beats the smooth pilot at `stairs` | it does not, at $n=10^5$ |
| 11 | `poles` | every rule with equal bins is far behind at $\beta\ge\frac14$ | one of them has $Q<2$ at $n=10^5$ in `end` |
| 12 | `tails` | equal bins on the range of the sample fail at heavy tails | their $Q$ does not grow as the tail gets heavier |
| 13 | `onset`, `hidden` | the forest beats all single histograms on smooth densities and loses at narrow ripples | one of the two is wrong at $n=10^5$ |

## The advice

For a rule and a problem, its *regret* is its $Q$ over the least $Q$ of rules 1 to 18 there. The advice is the rule whose largest regret over the problems is least, for $n=10^3$ to $10^5$. The uniform density is left out of this and reported alone, since a rule can have loss $0$ there. That choice is made on the benchmark, so the benchmark cannot confirm it. So we then draw 100 new densities from the law behind [`drawn`](../benchmark/cards/natural.md), with new seeds, and run all rules on them once.

## What favours us

The [benchmark](../benchmark/README.md) says it about the densities. In this study:

* The loss is squared error. RMG, AIC, Birgé and Rozenholc, Bayesian blocks and the random histogram are made for likelihood.
* On $[0,1]$ every rule is told the domain.
* The constants of our rules come from earlier simulations with similar shapes, such as $\frac12+x$ with a bump or with jumps.

## Steps

1. **Write the rules** in one C++ program with a Python driver. Check each against its original program, if there is one (`histogram`, `ftnonpar`, `rpart` and `astropy`), or else against a slow exact version and the numbers in our notes. Measure the times. All this uses densities outside the benchmark.
2. **Freeze.** Write every setting, tie rule and seed of both rounds into `SPEC.md`. A second agent reads code and specification. Then commit, with a hash. From here on only errors are corrected, and each correction is listed.
3. **Round 1**, smallest $n$ first. Commit the summaries after each part.
4. **Round 2.**
5. **Sensitivity, advice and new densities.**
6. **Write up**: this note becomes the entry, and the main table goes into the survey.

**Time.** About 12 hours on four cores, after samples at $n=10^5$ were cut from 40 to 24. Most of it goes to the average of trees and to Bayesian blocks.

**What is kept.** Code, summaries and covariances are committed. The loss of every rule on every sample is too large for Git, and the seeds give it back.

## Where to resume

Steps 1 and 2 are done. Step 3 runs on [Modal](modal_app.py) if a token is at hand, and otherwise with [`jobs.py`](jobs.py), about 12 hours on four cores. Raw output stays out of git. Its summaries go to `results/`.

1. **Check.** In `oracle/comparison`, `python3 -c "import run; print(run.code())"` must print the hash in [SPEC.md](SPEC.md).
2. **Modal.** Its client reads `MODAL_TOKEN_ID` and `MODAL_TOKEN_SECRET` from the environment and speaks only HTTP/2. In a cloud session the hosts `api.modal.com` and `input-plane.us-east.modal.com` must be allowed, and no network secret may be stored for the first, since the proxy then opens the connection and speaks HTTP/1.1. Set `MODAL_IMAGE_BUILDER_VERSION=2025.06` if the workspace has an older default. Install with `pip install "modal[api-proxy-support]==1.7.1"`.
3. **Trial.** Done on 2 January 2027, on five files with all rules, at $n=10^3$ and $10^4$, with one run of `--vary`: all losses agree to $10^{-9}$. The number of bins differs in 9 cases, where two partitions have the same loss.
4. **Runs.** `modal run modal_app.py --out OUT --parts 1a,1b,1c,1d,1e`, then `2a,2b,2c,2e`, then `va,vb` and `na,nb,nc`. Files that exist are skipped, so a stopped run can be started again.
5. **Summaries.** `python3 summary.py main OUT 1a 1b ...`, with separate calls for the parts with other rules (`choice`) and other constants (`vary`). Then `judge.py`. Commit after each part.
6. **Then** steps 5 and 6.
