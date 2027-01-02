# `equal-choice`

* **Question.** How well do cross-validation and AIC choose the number of equal bins?
* **Factor.** Arm 1, for cross-validation: $u=\int ff'^2/(\int f'^2\int f^2)$, from $0.4$ to $1.25$. Arm 2, for AIC: $\rho=(\int\frac{f'^2}f/\int f'^2)^{1/3}$, from $0.45$ to $1.6$.
* **Families.** Arm 1: a narrow peak at the bottom of a valley and a hill beside it. The peak is `round` (raised cosine) or `sharp` (a corner, which (S) allows). Arm 2: `spike`, a round peak in a valley, and `exp`, the cut exponential $e^{-rx}$.
* **Held fixed.** Arm 1: $F=2$, $J=6.5$, and $\rho=1$ ($0.92$ for `round-u1`, where $1$ is not possible). Arm 2: $F=2$ for `spike`, $1.04$ to $1.06$ for `exp`. In `exp` $u$ is $1.27$ to $1.33$.
* **Control.** `ramp-s9.6`, with $F$, $u$ and $\rho$ near $1$.
* **Range of $n$.** From $10^3$. The peak of `spike-rho1.6` has a mass of $0.0026$ and shows only from about $10^5$.
* **Expected.**
  * Cross-validation matches the best number of bins to first order and loses $(1+3u)^{-1/2}$ of the hindsight gain ([Theorem 6.2](../../survey.md#equal-bins-aic-and-hindsight), **Lean**): $0.67$ at $u=0.4$, $0.50$ at $1$, $0.46$ at $1.25$. The gain has order $\sqrt{\log n}\,n^{-1/6}$ of the loss, so this is a small effect. Count on many samples.
  * AIC aims at $\rho$ times the best number, and loses the factor $\frac{2\rho+\rho^{-2}}3$ in squared error already at first order ([entry](../../entries/regular.md#aic-and-cross-validation), **Conjecture**). That is $1.95$, $1.33$, $1.05$ at $\rho=0.45,0.6,0.8$, and $1.05$, $1.20$ at $1.25,1.6$.
  * The mean losses agree for $\rho<1$. At $n=10^5$ a typical number of bins near the one that is best in the mean for likelihood has $1.94$ and $1.97$ times the least squared error at $\rho=0.45$, and $1.33$ at $0.6$. All nine levels are within 2 percent of the formula (**Computer-assisted**, likelihood to first order, `python3 cards.py equal-choice`). What AIC itself does is not computed here.
  * In likelihood loss AIC loses $\frac12$ of the gain at every $\rho$ ([Theorem 6.1](../../survey.md#equal-bins-aic-and-hindsight), **Lean**).
* **Near misses.** `cusp-S0.55` and `cusp-S0.75` have a peak with exponent $e<1$ and break (S). The integral there has order $t^{2e-1}$, and the gain is at most $\sqrt{\frac43(1-\frac{2e-1}4)}$ of its usual size ([entry](../../entries/regular.md#what-hindsight-gains), **Lean**). The limits come late: for $e=0.55$ the bias at $n=10^6$ has only $0.43$ of its limiting constant, and $E_n/V_n=2.1$ while $F=2.8$.
  `zero-S0.75` is a zero with exponent $0.75$. It breaks (S), and $f\ge\varepsilon$ as well, which only AIC needs. `triangle`, $f=2x$, breaks only $f\ge\varepsilon$: $\rho=\infty$, and AIC should take too many bins by a growing factor (**Conjecture**).
* **Should lose.** AIC at $\rho=0.45$, by a factor of two. Cross-validation most at small $u$.
* **Moves along.** In arm 2 $J$: from $37$ to $2.4$ for `spike`, from $16$ to $2.3$ for `exp`. Compare ratios, not losses. $u$ of `spike` is $1.5$ for $\rho<1$ and $0.3$ to $0.5$ for $\rho>1$. In arm 1 $\Theta$ is $3.5$ to $4.6$, and there are $3$ to $7$ turns. `exp-rho0.45` has $\min f=6\cdot10^{-9}$, so the theorem for AIC holds only formally there.
