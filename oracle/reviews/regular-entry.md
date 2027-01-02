# Review of the entry on equal bins

*Written by an AI agent that did not write the entry. No human has read this.*

Read: [the entry](../entries/regular.md) as of commit `8d099264`. Every result marked Lean was compared with the statement of its declaration. For the files in [`Share`](../lean/RegularSecond/Share/Main.lean) the definitions were read down to the histogram, the sample law and the loss. Proofs were read only there, and only for the structure. The axioms of the twelve theorems on shares were printed from a build made by another agent: only the three standard ones. Nothing was built again. Marks "Paper" were checked against the notes, and the proofs were not refereed again.

## Verdict

No theorem marked Lean says more than Lean. The general theorem is not vacuous and has no junk values. One sentence about what the note proves was wrong. It is corrected, and the long section on one number is split in two.

## Corrected

1. *Other local forms.* The entry said that the note allows weights that depend on the place of the bin. It does not. In [section 4 there](../notes/regular-ranking.md#4-local-forms) a bin is split in $p$ cells, and the weights may depend on the cell *within* the bin. The entry now says only that the note allows other local forms.
2. *16 and 19 percent.* The answer said "in our example" and did not name the density or the loss. They are for $\frac12+x$ and likelihood loss. The sentence before is about both losses, and the only example named nearby, in the setting, is $6x(1-x)$ with squared error, which happens to give 16 percent at another $n$.
3. *The local form.* The ranges of the sums were missing. The pairs of bins are inside $[0,1]$, with $j\le m-l$.
4. *The heuristic.* It said that the noises are nearly independent "apart from a part that all share", but not how large this part is, so a reader could not get $\gamma_n$ from it. It now gives the size: two thirds of the variance. It also says why the correlation gives the share.
5. *"The lowest of these noises"* in Theorem 2 referred to nothing nearby.
6. *Range of $m$ in Theorem 4.* The estimate of $m_0$ chooses from its list, not from the common range. The row with a weighted mean is proved in Lean for the smallest minimizer. Both are now stated.
7. *Several origins.* The rule in `finite_origins` needs (S). The sentence did not say so.
8. *Length.* The heuristic, with the reason why usual scores lean the wrong way, now comes first and can be read alone. The theorem has its own [heading](../entries/regular.md#the-general-theorem). The version with the exact mean loss (`share_law_mean`) moved to the [note on Lean](../notes/regular-second-order-lean.md#done-the-constant-and-the-ranking-on-01). An example in Lean (`ramp_shares`) is now cited. No hypothesis was dropped.

## The general theorem against Lean

| In the entry | In Lean | Result |
|:--|:--|:--|
| $Z(m)$ | `form` = `quadPart` + $v\cdot$`slopePart`, with the exact means of $\xi_j^2$ and $(\xi_{j+l}-\xi_j)^2$ subtracted | Equal |
| Noise of the loss | `lossAt_split` with weights $a_0=1$, $v=0$ | Equal, for samples inside $(0,1]$, that is, almost surely |
| $\sigma$, $u$, $\rho$ | `formSize`, `slopeRatio`, `noiseShare` | Equal. $a_{K+1}=0$ comes from the field `lags` |
| $M$, $\min M$ | `smoothRisk`, `floorRisk` $=\frac{3m_0}{2n}$ | Equal. The minimum is over real $m>0$ |
| Range of $m$, $\alpha_n$ | `menu`, `slope`, `slow` | Equal |
| (R1), (R2) | `rest`, `close` | As written, for every $\theta>0$ |
| Conclusion | `HasShare`: the event that some minimizer is off by more than $\varepsilon$ has outer probability tending to zero | Agrees, for all ties. For large $n$ the range is finite and not empty, so there is a minimizer |

The hypotheses can be met: hindsight, every rule with differences of counts and, after a positive factor, cross-validation are cases, and `ramp_shares` states them for $\frac12+x$. The weights and the score agree with the displayed forms: biased cross-validation is $a=(2,-1)$ with $10\frac mn$ added, and cross-validation is $a_0=-1$, $v=-2$. `plug_in_share` and `geometric_coarse` agree with the text on the rounding, the two conditions on the list, the accuracy and the range of $j$. Whether the estimate exists is not part of the theorem. `ramp_plug_in` uses the exact value of $\int f'^2$, so it only shows that the hypotheses can be met.

## The other Lean marks

Theorems 1 to 3, the rows in the mean, the first-order limits, the rates for likelihood, the bullets on AIC and cross-validation, and the section on the line agree with `hindsight_unit`, `formula_unit`, `limit_points_unit`, `sharp_unit`, `gain_unit`, `exact_choice_unit_rate`, `second_rare`, `gain_empirical_unit`, `exact_failure_of_share_lt_one`, `spline_sharp`, `classical_cost`, `perfect_cost`, `squared_costs`, `gain_limit`, `risk_level`, `aic_kl_top`, `equal_limit`, `subcritical_oracle`, `unit_of_second`, `hindsight_line`, `integer_menu_cost`, `separation`, `threshold_upper`, `threshold_sharp`, `exact_choice_line`, `finite_origins` and the example file.

## Numbers computed again

* Differences of counts: $K=1$ in the formula gives $\sqrt{1-\frac3{30}}=\frac3{\sqrt{10}}$, the value for biased cross-validation. Its weights are the best ones for $K=1$, up to a factor.
* $\frac12+x$: $\int f'^2=\int ff'^2=1$ and $\int f^2=\frac{13}{12}$, so $u=\frac{12}{13}$ and the share is $-\frac{\sqrt{13}}7=-0.515$. Also $\int f'^2/f=\log3$.
* $6x(1-x)$: $\int f'^2=12$, $\int f^2=\frac65$, $\int ff'^2=\frac{36}5$, so $u=\frac12$ and the share is $-0.632$. With $m_0=100$ we get $n=5\cdot10^5$ and $\gamma_n/R^*=0.157$.
* 16 and 19 percent: from the [output](../sim/regular/aic/ramp.csv) the gain is $0.671\,\gamma_n'$, the extra loss $0.800\,\gamma_n'$ and the ratio of the losses $1.425$. So $R^*=4.13\,\gamma_n'$, and the two are $16.2$ and $19.4$ percent. The same for the other two sizes gives the percentages in the survey.
* $\gamma_n$ from the heuristic: $\sqrt{2\cdot\frac34\log m_0}\cdot\sqrt{\frac23m_0\int f^2}/n=\gamma_n$.

**Is $\rho$ a correlation?** A simulation with 500 samples, where the average over $m$ near $m_0$ was removed from both noises (**Simulation**, code not kept):

| Density, $n$, range of $m$ | Biased cross-validation (limit $0.949$) | Cross-validation | Limit |
|:--|--:|--:|--:|
| $\frac12+x$, $10^6$, 35 to 75 | $0.933$ | $-0.503$ | $-0.515$ |
| $6x(1-x)$, $5\cdot10^5$, 69 to 130 | $0.937$ | $-0.623$ | $-0.632$ |

The standard deviation of the noise of the loss was 2 to 3 percent above $(\frac{2m_0}3\int f^2)^{1/2}/n$.

## Survey and few theorems

[Section 6 of the survey](../survey.md#equal-bins-aic-and-hindsight) agrees with the entry: the limits, the conditions, the role of zeros, the percentages and the correlation $-\frac12$. The rows on equal bins in [few theorems](../simplify/few-theorems.md) agree as well. One link there now goes to the new heading.

## Still open

* The paper proofs behind the two paper marks on correlations, and the row for the spline rule in the mean, were not refereed again.
* The simulations in the entry were compared with their tables, not run again.
* The comparison with earlier papers was not checked again.
