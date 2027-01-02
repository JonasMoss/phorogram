# Fourth check of the survey: section 8 and the other newer parts

*Written by an AI agent that did not write the survey. No human has read this.*

Question: are the parts of the [survey](../survey.md) right that were written after the [third check](survey-text-3.md)? These are section 8, the opening on the pruned tree and rough densities, parts of sections 1 and 5, the start of section 9, and open problem 9.

**Verdict.** Theorems 8.1 to 8.4 agree with Lean, apart from one row of a table that was too wide. Around the theorems one sentence was false, one question had a trivial answer, and four sentences said too much or too little. All are corrected.

## Corrected

1. *Section 8, the price of the pruned tree.* "$\lambda$ times the variance of the gain". It is the mean: without a trend $(N^+-N^-)^2$ has the mean $N$, given $N$. The [entry](../entries/roughness.md#6-a-histogram-from-the-sample-with-these-rates) has it right.
2. *Theorem 8.3, equal bins.* `equal_poles` is about the least mean loss over all numbers of bins. It does not cover a number chosen after the data. The row now says "before the data".
3. *Open problem 9.* For a piecewise constant $f$ with a jump at $\frac13$ the answer is no: a dyadic tree loses order $\frac{\log n}n$ and the oracle $\frac1n$. Such $f$ are now left out, also in the [entry](../entries/roughness.md#open).
4. *Opening, table.* The row on the pruned tree left out $J<\infty$. It also gave a finite limit, but only a bound is proved.
5. *Opening, rough densities.* "None of this needs a smooth $f$" included equal bins, which lose the rate at a jump. The sentence is now about $0.22\,J$ only.
6. *Section 5, the pruned tree.* "The right rate for rough densities too". For the class of Theorem 8.1 there is a logarithm. The text now names tame densities with $J<\infty$.
7. *Theorem 8.2, last part.* The text did not say what $k$ depends on. Like $C$, it does not depend on $f$.
8. *Section 8, first sentence.* "So far $f$ was in $H^1$". Theorem 7.2 has densities with poles. Now "mostly".
9. *Cross references.* [THREADS.md](../../THREADS.md) had the old number and a dead link for the open problems. [CONSOLIDATION.md](../../CONSOLIDATION.md) and the [sources](../notes/survey-sources.md) counted eight sections.

## Compared with Lean

Hypotheses, quantifiers, constants, "for large $n$", and what $C$ depends on. Nothing was built, and the proofs were not read.

| Text | Lean | Result |
|:--|:--|:--|
| 8.1 and its list | `rough`, `jumps`, `piecesPower`, `histogram_rule_fails`, `tame`, `best_rate` | Agree. The density at $p=\frac23$ has $V_{2/3}(f^2)<\infty$ by `ConditionA.two_thirds` |
| 8.2 and the text after it | `flat_rule`, `class_bound`, `log_needed`, `flat_tree` | Agree, apart from points 1 and 7 |
| 8.3 | `best_poles`, `equal_poles`, `flat_rule`, `pole_order` | Agree, apart from point 2. For $\beta\le\frac14$ the lower bound for the pruned tree is that of the oracle |
| 8.4, all twelve cells | `class_rate`, `border_rate`, `best_class`, `equal_class`, `equal_class_two` | Agree |
| Section 1, "What is proved" | `one_formula` | Agrees |
| Section 5, prices and number of bins | `price_loss`, `rmg_below`, `number_price`, `hindsight_beaten` | Agree. $w=(\log n)^4/n$ is wide enough for `rmg_below` |
| 5.4 and the text around it | `one_bin`, `stuck`, `high_price` | Agree |

## Numbers and references

* Right: $\Lambda\approx\frac43\log n$, the shares $\frac34$ and $\frac32$, the limits $3.15$, $1.31$ and $3$, the factor $1.3$, and all exponents in section 8.
* $2.65$, $1.84$ and $1.46$ are those of the [entry](../entries/attainment.md), for all cuts on a grid and averaged over six densities.
* The theorem and section numbers in the survey, and in Lean comments and notes that name the survey, are right after point 9. The [older](survey-text-2.md) [reports](survey-text-3.md) keep the numbers of their time.
* Credits in section 8 were compared with the entry, not with the papers.

## Not changed

* The comment at the top of [FlatPrice.lean](../lean/Survey/FlatPrice.lean) has the error of point 1.
* [THREADS.md](../../THREADS.md), row D5, marks the failure at $p=\frac23$ as Paper. It is Lean.
