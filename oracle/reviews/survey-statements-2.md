# Second review of the statements in the Survey folder

*The numbers are those at the time of the review. Theorem 5.3 (`number_price`) is no longer numbered, and 5.4 and 5.5 are now 5.3 and 5.4.*

Question: do the short Lean statements of the [survey](../survey.md) say what its theorems say? This continues the [first review](survey-statements.md). Lean checks the proofs, so they were read only where a statement was changed. *Written by an AI agent that wrote neither the statements nor the survey. No human has read this.*

**Result.**

* No statement was found to be false, empty, or true only because of a junk value.
* One comment was false. It said that cross-validation always loses at least half of what hindsight gains.
* One statement left a number open: in `number_price` nothing said what $D(0)$ is, and $\inf_pD(p)$ includes it. It does now.
* Two statements were weaker than they could easily be: `weighted_loss` and `no_variance_limit`. Both are stronger now.
* The survey left out a few details. Each is now a short addition, see [section 4](#4-changes-in-the-survey-and-the-entries).

**How it was checked.** Each statement was read with the definitions below it, down to Mathlib or to a library definition with a clear meaning, and compared with the numbered theorem. The changed files and their Check files were compiled. They use the three standard axioms.

## 1. The new statements

| Survey | Lean | Verdict | Remark |
|:--|:--|:--|:--|
| 1.1 | [`one_formula`](../lean/Survey/Formula.lean) | the same | The integral over $f'\ne0$ exists, since it is that of an integrable function. Places with $f=0$ and $f'\ne0$ have measure zero |
| Other losses | [`weighted_loss`](../lean/Survey/Formula.lean) | changed | It did not say that the mean is finite. For the uniform density the limit is 0, which a mean that does not exist would also give |
| 3.5 | [`list_length`](../lean/Survey/Lists.lean) | the same | A list is finite and not empty, so the infimum is a minimum and its mean exists. If $b_n<0$ there is no list. If this happens for infinitely many $n$, both sides of each equivalence fail |
| 4.4 | [`factor_five`](../lean/Survey/TwoSlopes.lean) | a little stronger than the survey was | Lean allows a random seed, with any law that is the same for all $n$. A ratio with denominator 0 is $0$ or $\infty$ in Lean. Since the limit is 5, this happens for finitely many $n$ only. The functions are densities once $\lvert b_n\rvert\le2$, so for all large $n$ |
| 5.3 | [`number_price`](../lean/Survey/NumberPrice.lean) | changed | See below |
| 6.1 | [`aic_cost`](../lean/Survey/EqualBins.lean) | the same | See below |
| 6.2 | [`cross_cost`](../lean/Survey/EqualBins.lean) | the same, comment corrected | See below |
| 7.1 | [`number_and_contents`](../lean/Survey/Contents.lean) | a little stronger | One event for all sequences of partitions. The shares converge in total variation. $\kappa>0$ is `bin_constant` |
| After 7.1 | [`few_suffice`](../lean/Survey/Contents.lean) | the same | It counts all bins, also empty ones, as the survey does. Since $\tau_n>0$ such partitions exist |
| 7.2 | [`normal_limit`](../lean/Survey/CountLimit.lean) | the same, with the loss as now explained | See below |
| After 7.2 | [`no_variance_limit`](../lean/Survey/CountLimit.lean) | changed | It excluded finite limits only, so the ratio could have tended to infinity. Now: two finite limit points |
| Flat pieces | [`one_best`](../lean/Survey/OneBest.lean) | the same, with the convention as now explained | An observation at an edge may count for either side |
| 7.3 | [`grid_order`](../lean/Survey/GridBins.lean) | the same | The constants do not depend on $n$ or $M$. The lower bound is positive, so the mean exists |

**5.3.** $D$ is fixed by the fits, as the limit of $nw\,\mathbb EL_k$. This needs every $p$ to be the price of some $z$. The statement had that for $p\ne0$ only. The library has it for all $p$ ([`prices`](../lean/NumberPrice/Main.lean)), and now so has the statement. The losses are at most of order $1/w$ for a given sample size and measurable, so their means exist.
One weakness stays. The numbers $k$ are chosen for every $n$. If $w_n>1$ for a small $n$, there is no such $k$, and the first two parts are empty for this sequence $w_n$. Only large $n$ matter, so one can change $w_n$ there. The comment now says this.

**6.1: empty bins.** Yes, the survey says that the histogram is then mixed with the uniform density of weight $\frac1n$. Lean does the same, `filled`, in the loss only. AIC itself uses the plain histogram, in both. The mixed histogram has integral 1, so the loss is nonnegative and the infimum over $m$ is one. For a fixed $n$ and $m$ the loss is bounded, so $R^*$ is not lowered by a mean that does not exist.
The quotient by $\Gamma$ is not 0/0 for large $n$, since it tends to $\frac12$.

**6.2.** The comment in `EqualBins.lean` said that the share $1/\sqrt{1+3u}$ is at least $\frac12$. That needs $u\le1$, and $u$ has no upper bound. Take a tent of height 3 and width 0.05 on a constant, with total mass 1. Then $u=1.85$ and the share is $0.39$ (numerical integration). Higher and thinner tents give smaller shares. The survey and the entry did not make this claim.

**4.4: random seeds.** The [entry](../entries/attainment.md#weak-trends) had them, the survey did not. Now it has.

**7.2: partitions.** Lean has one definition for all densities: finitely many disjoint bins with both edges in the interval that contain all observations. The histogram is 0 elsewhere. On $[0,1]$ this gives the same losses and the same numbers as partitions, because a gap can be filled with empty bins, and these are not counted.
Lean takes $\int(H^2-2Hf)$ as the loss. That differs from $\int(H-f)^2$ by $\int f^2$, which is infinite for a Beta or Gamma density with a parameter at most $\frac12$. For these the survey's loss was infinite for every histogram, so "least loss" had no meaning.

## 2. The examples

All nine Check files apply the theorem to a concrete density, $\frac12+x$ except where the theorem names its own.

* `NumberPriceCheck`, `EqualBinsCheck`, `ContentsCheck` and `OneBestCheck` also show that the fits, choices or partitions exist. In `GridBins` this is the theorem `exists_bestOnGrid`.
* `OneBestCheck` also has the uniform density, and `FormulaCheck` a cost with its curve: fixed bins, $\psi(r)=r+\frac1{12r^2}$.
* `normal_limit` has no hypotheses. The example takes the standard normal and the Beta(2,1) density.
* For the existence of $B$ in `factor_five` and `list_length` nothing is needed: the classes are not empty.

## 3. The older statements against the present survey

| Survey | Lean | Verdict |
|:--|:--|:--|
| 2.1 | `fixed_bins` | the same |
| 2.2 | `few_edges` | the same |
| 3.1 | `oracle_loss`, `constant` | the same. The survey rounds the bounds on $C$ outwards |
| 3.2 | `more_observations` | the same, and the least sample size exists |
| 3.3 | `bins_needed` | the same. Lean says "some partition has loss at most $(1+\delta)L_*$" for the ratio. The two agree when $L_*>0$ |
| 3.4 | `menu_limit` | the same. Where $f'=0$ the integrand is 0 |
| Shares of bias and noise | `shares` | the survey did not say that the rule takes countably many values. Now it does |
| 3.6 | `one_bin` | Lean is stronger: one variable bounds all greedy rules at once |
| 4.1 | `use_twice` | the same |
| 4.2 | `spline_pilot`, `every_class` | the same. Lean also has a bound without a limit |
| 4.3 | `no_uniform` | the same, with the order of the quantifiers as in the survey |
| 5.1 | `wide_fit` | the same. Lean has more scores |
| 5.2 | `price_loss`, `price_floor` | the same, but in Lean $f$ is $C^2$ on the whole line. Every $C^2$ function on $[0,1]$ has such an extension |
| 5.4 | `rate_iff`, `small_floor` | the same. "Mean loss" in Lean is the mean of one variable that bounds the loss for all ways to break ties |
| After 5.4 | `high_price` | the survey did not say that the price depends on the multiple of $\log n/n$. Now it does |
| 5.5 | `string_risk`, `string_constant`, `string_rule` | the same. Lean also allows a radius that depends on the sample |
| 6.3 | `gap_four`, `gap_two` | the same |

## 4. Changes in the survey and the entries

1. *4.4.* Random numbers do not help.
2. *5.3.* Every real $p$ is the price of some $z\in(0,1]$.
3. *7.2.* The histogram is zero outside its bins, and the loss without $\int f^2$ where this is infinite. Also in the setting of the [entry](../entries/best-partition.md#setting).
4. *After 7.2.* The variance divided by $n$ has two limit points. Also in the entry.
5. *Flat pieces.* An observation at an edge may count for the bin on either side. Also in the entry.
6. *Sections 3 and 5.* What a rule is for the shares of bias and noise, and what the high price for trees depends on.

## 5. Can a statistician read them?

Mostly yes: each new file has its words first and one theorem at the end. Three places need more patience.

* `Costs` (6.1 and 6.2) holds hypotheses and conclusions in one definition. Read it before the theorem. It saves writing them twice.
* `one_best` uses the list of pairs (edge, number of observations to its left) from the library, unlike all other files. The comment at the top explains it. Nothing in the folder proves that this agrees with `hist` when no observation is at an edge. That is clear from the definitions.
* `number_price` is the longest. Its first part, `IsPrice`, carries the meaning.

## 6. Not compared

The statements added after the first review that belong to no theorem listed above were not reviewed here: `string_shortest`, `shortest_iff`, `string_convex`, `menu_curve`, `bin_curve`, `slope_loss`, `balanced_exists`, and the changed `perfect_fails`, `hindsight_beaten`, `sample_rule`, `bins_rule` and `jumps`. The three statements changed here were written by this reviewer, so nobody else has compared them.
