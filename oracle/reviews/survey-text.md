# Review of the survey: the opening and sections 1, 2, 3 and 6

*Written by an AI agent that did not write these sections. No human has read this.*

Read: [the survey](../survey.md) as of commit `af2f5efe`, after the merge that added `more_observations` and the new statement of `one_bin`. Each theorem was compared with its Lean statement and the definitions that decide its meaning. No Lean file was built, no Lean proof was read, and no simulation was run again. Sections 4, 5 and 7 were not reviewed.

## Verdict

No theorem is wrong, and all numbers for $f=\frac12+x$ are right. Three sentences were changed for their marks, and one for its scope.

## Corrected

1. *Section 3, the shares of bias and noise.* The text gave the shares one third and two thirds for the oracle itself. Lean (`shares`) has them for every rule whose mean loss equals that of the oracle to first order. The text now says this.
2. *Section 3, changes of bin width.* The threshold $n^{1/3}$ had no mark. It is Lean, `oracle_gap_iff`.
3. *Section 6, the spline rule* that finds the number hindsight picks had no mark. It is Lean, `exact_choice_unit_rate`.
4. *Opening.* The status line did not count sections 4, 5 and 7.

## Compared with Lean

| Statement | Lean | Result |
|:--|:--|:--|
| 1.1, and the weighted loss | `one_formula`, `oracle_weighted` | Agree |
| 2.1, 2.2 | `fixed_bins`, `few_edges` | Agree. The list in 2.2 has exactly $K+1$ edges, with $0$ and $1$ |
| 3.1, 3.2, bounds on $C$ | `oracle_loss`, `constant`, `more_observations` | Agree. Lean has $0.11826<C<0.32509$, and a factor between $4.046$ and $18.45$ |
| 3.3, 3.4, the two tails | `bins_needed`, `menu_limit`, `bins_tail`, `menus_tail` | Agree |
| 3.5 | `budget_iff`, `sharp_budget_iff` | Agree. Lean states it also for information in nats |
| 3.6, and stopping | `one_bin`, `stuck` | Agree. Lean bounds all greedy rules at once by one variable with mean at most $A_fn^{-2/3}$, which gives the text for each rule with a measurable loss |
| 6.1, 6.2 | `classical_cost`, `squared_costs` | Agree |
| 6.3, the factor two, hindsight | `gap_four`, `gap_two`, `hindsight_cuts` | Agree |

## Numbers computed again

For $f=\frac12+x$ unless stated.

| Section | Number in the text | Computed |
|:--|:--|:--|
| 1 | Natural lengths at $n=1000$ from $0.08$ to $0.11$, and $0.1$ in the middle | $0.0794$, $0.1145$, $0.1000$ |
| 1, 2 | 10, 22 and 102 natural lengths, $J=0.990$ | $10.21$, $21.99$, $102.06$, $J=0.9903$ |
| 2 | $C_{\rm fix}\approx0.8255$ at $h\approx1.8$ | $0.82548$, $1.817$ |
| 2 | The formula for the expected loss with $m$ equal bins | Agrees with the direct sum over bins |
| 2 | Best $m$: 6, 12, 55, with losses $0.00723$, $0.00167$, $0.0000815$ | $0.007234$, $0.001670$, $0.00008146$ |
| 2 | Limits $0.00825$, $0.00178$, $0.0000825$ | $0.008255$, $0.001778$, $0.00008255$ |
| 2 | Widths from $0.14$ to $0.21$, limit $0.8175$ | $0.1442$, $0.2080$, $0.81751$ |
| 2 | $6x(1-x)$: $1.89$ and $1.37$ | $1.8899$, $1.3689$ |
| 3 | $C_{\rm fix}/C\approx3.75$, factor $7.3$, with $C=0.220$ | $3.752$, $7.268$ |
| 3 | $0.0022$, $0.0082$, about 7000 observations | $0.00218$, $0.00818$, $7268$ |
| 3 | Multiples of $0.01$: about ten edges per natural length, a third more | $9.8$ edges. Interpolation in the table with the power $r^{-1/2}$ gives about 36 percent |
| 3 | Ten bins: a seventh more. Greedy: $1.3$ times | $E(1)=0.250$ in the [entry](../entries/oracle-loss.md#one-formula) gives 14 percent. $0.29/0.22=1.32$ |
| 6 | $0.52$ for cross-validation | $u=\frac{12}{13}$, $\frac{\sqrt{13}}7=0.515$ |
| 6 | 25 and 57, 20 and 31, 16 and 19 percent | Agree with the stored simulation output |
| 6 | Loss $\frac1{48}$, heights $\frac34$, $\frac54$, hindsight at most $\frac2n$ | Agree |
| 6 | $m\approx0.42$ | $4^{1/3}\operatorname{Var}Z=0.4184$, with $\operatorname{Var}Z=0.26356$ for the highest point $Z$ of $W(t)-t^2$ |
| 6 | At $n=1000$: $0.0042$, $0.0167$, $0.0019$, factor nine | $0.00418$, $0.01673$, $0.001875$, $8.9$ |

The simulated values $C\approx0.220$, $0.56$ to $0.25$ for lists of edges, and $0.29$ for greedy cuts were only compared with the entries.

## Remarks

* The widths $0.14$ and $0.21$ in section 2 come from the limit formula. With exactly six bins at $n=1000$, a numerical search finds widths from $0.135$ to $0.195$ and the loss $0.00713$ instead of $0.00723$. Five bins of unequal width, with loss $0.00720$, are also slightly better than six equal ones. This supports the remark that it is not worth the trouble.
* [README.md](../README.md) and [CONSOLIDATION.md](../../CONSOLIDATION.md) still say that only sections 1, 2, 3 and 6 are written.
