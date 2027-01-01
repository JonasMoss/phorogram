# Review of the statements in the Survey folder

Question: do the theorems in [oracle/lean/Survey](../lean/Survey/README.md) say what their comments and the [entries](../entries) claim? Lean checks the proofs, so they were not read. *Written by an AI agent. No human has read this.*

**Result.**

* No statement was found to be false, contradictory or true only because of a junk value.
* Four statements are weaker than their comments were: `sample_rule`, `one_rule`, `high_price` at $w=0$, and `spline_matches`. The comments are corrected.
* Two statements leave a gap that a reader cannot close from the statement alone: `perfect_fails` and `hindsight_beaten` do not say that the means they compare are finite and positive. Both are true in the proof.
* Four comments had the wrong theorem number. The entry on the taut string gave a definition that is not the one in Lean. These are corrected.
* No Lean statement was changed. Section 4 lists proposed changes.

**Fixed since.** All proposals of section 4 and the gaps named in section 1 are closed, see [section 6](#6-fixed-since). Sections 1 to 5 describe the files before that, under the old names.

**How it was checked.** By reading each statement with every definition below it, down to Mathlib or to a library definition with a clear meaning. The changed files and the new examples were compiled, see section 5.

## 1. Definitions

| Definition | What was asked | Verdict |
|---|---|---|
| `Density` | Can `deriv` be junk? Absolute continuity gives a derivative almost everywhere, and a set of measure zero does not matter. Values outside $[0,1]$ do not matter | correct |
| `Slope` (width and price) | $f$ must be $C^2$ on all of $\mathbb R$, so here values outside $[0,1]$ do matter. Every $C^2$ function on $[0,1]$ has such an extension | correct, a little narrow |
| `hist`, `count` | Bins are $[a,b)$. An observation at 1 is in no bin and the histogram is 0 there. Such observations have probability 0 | correct |
| `best`, `oracle` | An infimum of nonnegative numbers. It is 0 for a class without partitions, as `atMost 0` or menus without 0 or 1. In the theorems this happens for finitely many $n$ only | correct, comment now says so |
| `HasRisk` | It contains integrability for all large $n$, so the mean is not junk | correct |
| `IsRule` | The partition is computed from the sample only and is measurable. $f$ does not occur | correct |
| `C` | Pinned down as the limit for Brownian motion by `constant` | correct |
| `κ` | Only $\kappa>0$ is stated in this folder | comment corrected |
| `G` | Pinned down by `string_constant` | correct |
| `menuCurve`, `binCurve` | Described in words. The library definitions agree with the words: `phi r` is the limit of the mean cost on a grid of width $1/r$, and `priceP s` is an infimum over finite chains with price $s$ per bin. No statement here ties them to Brownian motion | comment corrected, proposal 6 |
| `menu` | Contains whole intervals where $\rho=0$. The theorem has $\rho\ge c>0$ | comment corrected |
| `IsString` | A path in the tube that turns only at the walls. "Shortest path" is not proved anywhere in Lean | comment and entry corrected |
| `spline` | The score sums over pairs $i\ne j$. For $n=1$ there is one candidate | comment corrected |
| `Matches` | The ratio must tend to 1, so a mean that is 0 by junk cannot satisfy it for infinitely many $n$ | correct |
| `Fit`, `Minimizes` | Measurable, for every sample. A choice exists only if $w\le1$ | correct |
| `Grown` (trees) | A tree is finite and full. At $w\le0$ none exists if every bin has an offered cut | see `high_price` |
| `Greedy`, `treeLoss` | The infimum over the depth is the limit, since the loss falls and is at least 0 | correct |

For the uniform density $J=0$. Limits are then 0, and theorems with ratios ask for `NotUniform`.

## 2. The theorems

"Correct" means that the statement says what the comment and the entry say. "Example" is about the Check file.

### The best partition

| Theorem | Verdict | Remark |
|---|---|---|
| `oracle_loss` | correct | Mean and almost sure are separate parts. |
| `constant` | correct | For every Brownian motion. Example with an existing one added. |
| `fixed_constant`, `fixed_bins` | correct | The partition may depend on $f$ and $n$. |
| `hindsight` | correct | The least sample size is a minimum that exists, so the infimum of an empty set does not occur. |
| `any_fine_edges` | correct | One error term for all sets, so the set may depend on the sample. |
| `shares` | correct | The rule must have the risk of the oracle. |
| `bins_needed` | correct | In probability. |
| `bins_limit` | correct | In mean only. The entry also has the limit in probability, and allows the uniform density. |
| `menu_limit` | correct | In mean. $\rho\ge c>0$ almost everywhere. |
| `best_menu`, `best_density` | correct | "Exactly one" is up to sets of measure zero. Now said. |
| `bins_tail` | correct | The number $c>0$ is the same for all $f$. The entry also gives the least number of bins for a given excess. |
| `menus_tail` | correct | The bound for uneven sets is a lower bound, first $l$ large, then $n$. The entry also names the densities that attain the limit. |
| `curves` | correct | The entry also has the lower bound $1/(12r^2)$ for the menus. |
| `few_edges`, `menu_order` | correct | The constants of `menu_order` depend on $f$. |
| `jumps` | correct | Does not say that the integral is finite. It is, for bounded variation. |
| `unbounded` | correct | One rule for each domain and each class, a function of the sample. Only its loss is known to be measurable. |

### Matching the oracle

| Theorem | Verdict | Remark |
|---|---|---|
| `use_twice`, `attain`, `attain_ae` | correct | The pilot must be measurable, and square integrable for every sample. |
| `spline_pilot` | correct | |
| `every_class` | weaker than the entry | It needs a limit $a\,n^{-2/3}$ for the oracle of the class. The entry has the difference of the root risks for every countable class. |
| `linear_time` | correct | The number of steps is what the program itself counts, with unit cost arithmetic. |
| `one_rule` | comment corrected | It said that the oracle has the same number and contents of bins. That is in the [entry on the best partition](../entries/best-partition.md), not here. |
| `no_uniform` | correct | The entry adds $\max f\ge1+\eta$, and the balls in $H^1$. |
| `bins_rule` | weaker than the entry | As `every_class`. For $l\le0$ it allows one bin. |

### The taut string

| Theorem | Verdict | Remark |
|---|---|---|
| `string_exists` | correct | Holds for $\varepsilon\ge1/(2n)$. The entry asked for $\varepsilon>1/n$, now corrected. |
| `string_minimizes` | correct | At a jump of $g$ the larger one-sided limit counts. The entry did not say so, now corrected. |
| `string_risk` | correct | The radius may depend on the sample. |
| `string_constant` | correct | Example with an existing Brownian motion added. |
| `string_rule` | correct | Number of the corollary corrected. |
| `string_fails` | correct | Does not say that the second density is not in $H^1$. |
| `local_bound` | correct | Uses lower integrals, so a loss that is not integrable counts as infinite. |

### The number of bins

| Theorem | Verdict | Remark |
|---|---|---|
| `gap_four` | correct | $m$ is the same for all fits. The example showed only that best cuts exist. An example with fits is added. |
| `gap_two` | correct | It had no example. One is added. |
| `perfect_matches`, `held_out_matches` | correct | Only in the two ranges of widths, as the entry says. Number of the second corrected. |
| `spline_matches` | comment corrected | It omitted that the least loss must have a finite mean, and $w\le1$. |
| `charged_matches` | correct | |
| `perfect_fails` | true, but open to junk | $20a\le b$ would hold with $a=b=0$ if neither mean were finite. The library has $b\ge\frac53$ and $a\le\frac1{12}$. Proposal 1. |
| `hindsight_beaten` | true, but open to junk | A quotient with denominator 0 is 0 in Lean. The denominator is in fact positive. Proposal 2. |

### Width, price and trees

| Theorem | Verdict | Remark |
|---|---|---|
| `wide_fit` | correct | $K$ merely exists. The entry says what it is, and also allows the uniform density and every $\alpha$ with a suitable tolerance. |
| `price_loss` | correct | Written with $\lambda-\Lambda-\frac53\log\Lambda\to\pm\infty$. This is section 3 of the entry, not the window $b_n$ of its Theorem 2. |
| `price_floor` | correct | |
| `similar_neighbours` | correct | The conditions are for every sample. It had no example. One is added, with equal bins. |
| `high_price` | comment corrected | At $w=0$ no grown tree exists, so the part on prunings is empty there. The part on the best tree is not. |
| `low_width` | correct | One event for all offers and all fits. |
| `large_floor`, `small_floor`, `rate_iff` | correct | `best_exists` shows that the trees exist. |
| `real_cuts` | correct | Needs only $C^1$ with $f'\ne0$. The entry says $C^2$ and then explains which rows need less. |
| `balanced_counts` | correct | No statement or example says that such trees exist. |

### Greedy splitting

| Theorem | Verdict | Remark |
|---|---|---|
| `one_bin` | comment corrected | It is for greedy rules with a measurable loss. That one exists is not proved. The entry says so, the comment did not. Proposal 3. |
| `safe_start` | correct | The mean is a lower integral, and the comment says so. |
| `equal_shares`, `stuck` | correct | The cut in `equal_shares` is without noise. |
| `odd_parts` | correct | For all greedy rules at once, so measurability is not needed. |
| `sample_rule` | comment corrected | It said that cross-validation chooses the spline. The statement only says that some choice works. The library has the choice. Proposal 4. |

## 3. Where an entry says more

These parts of the entries have a proof in a library, but no short statement in the folder:

* The least loss with a budget of bins, in probability, and the least number of bins for a given excess.
* The densities of edges that attain Theorem 7 on the best partition.
* The root risk bound for every countable class, and uniformity over classes with $|f'|\le A$ and Hölder slopes.
* The number of bins and their contents for the oracle.
* On the number of bins: the limits in Theorem 2, part 3, and Theorem 4 (two halves).
* The window of Theorem 2 on width and price, and the number of bins inside it.

## 4. Proposed changes to Lean statements

1. `perfect_fails`: add that both losses are integrable, and state $\frac53\le b$ and $a\le\frac1{12}$.
2. `hindsight_beaten`: state that the inverse ratio tends to infinity, or add that hindsight has a positive finite mean.
3. `one_bin`: bound all greedy rules at once by one random variable, as the library theorem `greedy_rate` does. Then no measurable rule is needed.
4. `sample_rule`: add `GreedyRule.CrossValidated s` and the measurability of `M`. Both are proved.
5. `every_class`: add the difference of the root risks from `class_data_driven`. Then no limit is needed.
6. Add statements that `phi` and `priceP` are limits for Brownian motion, as `constant` does for $C$. The same for $K$ in `wide_fit`.
7. `jumps`: add that the integral is finite, as `unbounded` does.
8. Rename one of the two `hindsight` (Oracle and Counts) and one of the two `Near` (TautString and TreePrices). At present these files cannot be imported together.
9. `rate_iff`: rename the bound variable `C`, which hides the constant $C$.

## 5. Check files

Examples were added for the Brownian part of `constant` and `string_constant`, for `gap_four` with fits, for `gap_two`, and for `similar_neighbours`. The four changed Check files compile and use only the three standard axioms. In the other files of the folder only comments were changed.

Still without a full example: `one_bin` (a measurable rule) and `balanced_counts` (that trees exist).

## 6. Fixed since

These changes were made after the review, by another AI agent. Which of them were reviewed later is in the [second review](survey-statements-2.md#6-not-compared). All of them are proved in Lean with the three standard axioms, and the Check files compile.

| Item | Now |
|---|---|
| 1. `perfect_fails` | States that both means are finite, that hindsight has at most $\frac1{12}$, and that perfect held-out data have at least $\frac53$. |
| 2. `hindsight_beaten` | States that for large $n$ both means are finite and that the mean of hindsight is positive. |
| 3. `one_bin` | One variable with mean $\le C_1n^{-2/3}$ bounds all greedy rules at once, and none does better than the oracle. A greedy rule with a measurable loss exists ([`Tame.exists_selection`](../lean/Greedy/RateChoice.lean)). |
| 4. `sample_rule` | The spline is the cross-validated one, and the number of blocks is measurable. |
| 5. `every_class`, `bins_rule` | For large $n$ the root risk exceeds that of the best partition in the class by at most twice the root risk of the spline plus $n^{-3/2}$ (`RootClose`). No limit is assumed. |
| 6. `menuCurve`, `binCurve`, $K$ | `menu_curve`, `bin_curve` and `slope_loss` say what they are, as limits for any Brownian motion. `wide_fit` uses this $K$. |
| 7. `jumps` | States that the integral is finite. |
| 8. Names | `hindsight` in Oracle is now `more_observations`, and `Near` in TautString is now `NearDensity`. No name is used twice in the folder. |
| 9. `rate_iff` | The bound variables are $a$ and $b$. |
| `IsString` | `string_shortest` and `shortest_iff`: a path in the tube is a shortest one if and only if it is the string. `string_convex`: the string has the least $\int\varphi(R')$ for every strictly convex $\varphi$. |
| `balanced_counts` | `balanced_exists`: for almost every sample the trees and their best prunings exist. |

The [second review](survey-statements-2.md) compares the numbered theorems of the survey with the statements as they are now.

Still open from section 3: the parts of the entries that have no short statement, except the root risk bound.
