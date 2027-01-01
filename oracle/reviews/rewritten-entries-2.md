# Review of four more rewritten entries

*Written by an AI agent that did not write the entries. No human has read this.*

Read: [matching the oracle](../entries/attainment.md), [the taut string](../entries/taut-string.md), [limited freedom](../entries/freedom.md) and [what the best partition looks like](../entries/best-partition.md).
The linked Lean theorems were compared with the text by reading their statements and the definitions that decide their meaning. No Lean file was built, and no Lean proof was read. The earlier versions are those at commit `46c6a29a`. "Fixed" means changed in the entry together with this review.

## Verdicts

| Entry | Verdict |
|:--|:--|
| Matching the oracle | Correct. One sentence about countable classes was incomplete |
| The taut string | Correct. One missing hypothesis and some undefined terms |
| Limited freedom | Correct after small corrections. One theorem lacked a hypothesis |
| What the best partition looks like | The theorems are correct. Two sentences in the summary promised more than the theorems give |

No theorem marked Lean was found to be false.

## Findings

**Serious** (the text said more than is true). Both are fixed.

1. *Best partition, summary, normal limit.* The text said that the number of bins is close to normal with variance about $0.375\,n$ for every $f$ without a flat piece. Theorem 4 needs a tame density. The same entry has a $C^\infty$ density, constant on no interval, for which $\operatorname{Var}m^\pm/n$ has no limit ([`noVarianceLimit`](../lean/TwoNormal/NoLimit.lean)).
2. *Best partition, summary, contents.* The text said that the Borel shares do not depend on $f$. Theorem 2 leaves out the uniform density, and by Theorem 3 heavy tails and steep poles have other shares.

**Moderate.** All are fixed.

3. *Freedom, "The tree itself may cost nats".* Lean ([`geometry`](../lean/HaarRisk.lean)) assumes that every tree gives each part at least the share $\eta$. The text did not say so, and neither did the old version.
4. *Freedom, "Many small local choices do help".* The statement on cells that stay whole or are cut at 40 or 60 percent is [`layout_separation`](../lean/HaarRisk/Aggregate.lean). The text linked `adaptive_separation`, which only speaks of lists of partitions at some rate of nats. Both are now given.
5. *Freedom, summary, pruning.* "The loss stays above $0.686$" left out that the cuts must be balanced and that the bound is for the limit. The constant is $0.68586$, so $0.686$ was also rounded the wrong way for a lower bound.
6. *Best partition, section 5, table.* The mode of convergence was missing. In Lean (`RatioOne`) it is in probability.
7. *Best partition, setting.* It did not say what a histogram is outside $[0,1]$. Theorems 3 to 5 need that the bins are bounded, lie in the domain and cover the sample.
8. *Taut string, section 3, best partition with a fixed budget.* The hypotheses on $f$ were not repeated ([`best_partition`](../lean/StringBins/FewBins.lean)).
9. *Matching the oracle, section 2.* The class of runs is not countable either, not only the first two classes.

**Small.** All are fixed.

10. *Freedom.* $C_{\rm fix}=0.82548$ was rounded to $0.826$.
11. *Taut string, Theorem 3.* The letter $x$ stood for a place, a level and $\mathbb E\,W(Z)$. The last is now $w$.
12. *Taut string, section 4.* The losses between $0.34$ and $0.42$ belong to the tube $\frac12n^{-1/2}$, with $k$ for the averages chosen from the sample. With the tube $n^{-1/2}$ they reach $0.48$.

## The variance sentence

Section 3 of the best partition has a lower bound for $\operatorname{Var}m^\pm/n$. It agrees with [`variance_lower`](../lean/VarLower/Final.lean): the same $v$ as in the normal limit, both counts, and every density on the line with two continuous derivatives near almost every point with $f'\ne0$. The part for $H^1[0,1]$ is marked Paper, as it should be. The wording was left alone.

## Lost in the rewrite

No hypothesis or mark was lost that matters. These details now stand only in notes, and the links lead to them:

* the greatest number of bins on grids between $n^{3/4}$ and $n^2$, zeros of $f$, and the range near $n^2$ ([note](../notes/grid-count-conjecture.md#more-on-the-order)),
* the index of written proofs ([list](../notes/theorems.md#where-the-written-proofs-are)),
* the definition of the pilot by likelihoods ([note](../notes/practical-first-estimate.md#the-rule-in-lean)),
* the formula for $D(h)$ and the results on the Brownian bridge ([note](../notes/weak-trends.md#in-lean)),
* the proofs of the bounds on $G$ ([note](../notes/taut-string-limit.md#8-the-size-of-g)).

## Formulas and numbers

Checked by hand or by a short computation, and correct:

* *Constants:* $C_{\rm fix}$, $C_{\rm prune}$, $G$ and its bounds, the factors $0.81$, $2.04$ and $1.04$, the sample size factors $1.39$ and $5.2$, $\pi^{-2/3}$, the first Borel shares, and the 17 percent for the worst case of the string.
* *Best partition:* all rows of the first table, where two terms of a minimum meet, $n^{4/15}M^{1/5}\int\theta^{4/5}$, and the order $n^{-5/3}$.
* *Freedom:* the exchange rate at both ends, and $(C_S-C)\,q$ between $0.44$ and $0.59$ in the table.
* *Matching the oracle:* the grid of 448 cells, $m^2\le4n$, $D=\frac1{60}$ for the line, the identity for the slope, and the wave that is orthogonal to lines on quarters.
* *Simulated tables* against their data or notes: scaling for three classes, constants of the string and of `pmden` at $n=10^5$, string against kernel, and the constants for split fractions.

The simulations were not run again.

## For a reader new to the project

Terms used before they are explained, or only behind a link:

| Term | Where | Now |
|:--|:--|:--|
| Local model | Taut string, section 3; Freedom, section 3 (as "Brownian model") | Glossed and linked at first use |
| Local model | Best partition, sections 1 to 6, explained in "Why" | Not changed. The idea is in the summary as "a line plus noise" |
| $\Theta$ | Freedom, summary, before its formula | Not changed. The sentence says that it depends on $f$, and the formula follows in the setting |
| Dense set of fractions | Freedom, last table | Explained below the table |
| o-minimal structure | Best partition, setting | Only the consequences are explained. That is enough to read the theorems |
| Least squares cross-validation, reflected kernel | Matching the oracle, section 5 | Standard terms |

## Not fixed

* *The best partition for the sample* ([entry](../entries/oracle-loss.md)) still has $0.826$ for $C_{\rm fix}$ on this branch. The review of that entry changes it on the branch `work/entry-checks`.
* The open question in Freedom asks whether a balanced tree reaches $0.686$. This is the rounded constant and was left.
