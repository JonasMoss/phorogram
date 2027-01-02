# `equal-vs-free`

* **Question.** What does it cost that all bins have the same width, and from which $n$ on does it show?
* **Factor.** $F=(\int f'^2)^{1/3}/J$: $1.5,2.5,5,10,20$, and $30$ for the bump.
* **Families.** `bump`: a raised cosine on a straight line, two turns. `step`: a logistic step on a straight line, monotone.
* **Held fixed.** $J=3$ for `bump` and $J=1$ for `step`, exactly. So the free bins see the same problem at all levels: from $n=10^4$ on $V_n$ moves by about 10 percent within a family, and the loss of equal bins by the factor $F$. Two dials are solved for $F$ and $J$: mass and width of the bump, width of the step and slope of the line.
* **Control.** `ramp-s9.6` and `square` from `onset`, both with $F$ near $1$.
* **Range of $n$.** A bump shows its $F$ once it has enough observations. $E_n/V_n$ is above $0.8F$ from $n=10^2$ on for $F\le2.5$, and from $10^3,10^4,10^5,3\cdot10^5$ on for $F=5,10,20,30$. The bump has $38$ to $1000$ observations then. At $n=10^3$ the bump with $F=30$ has three, and $E_n/V_n=1.7$.
  A step shows $F=5$ from $10^4$ on and $F=10$ from $10^6$ on. `step-F20` acts like a jump up to $10^6$: $E_n/V_n$ grows from $4$ at $10^3$ to $10$.
* **Expected.**
  * $E_n/V_n\to F$, up to the factor $1.003$ from the mean over $k$ ([Theorem 2.1](../../survey.md#2-the-oracle-before-the-data), **Lean** for the two limits with the best number of bins).
  * At $n=10^6$ the curves are within 3 percent of $F$ for all bumps and for steps up to $F=5$ (**Computer-assisted**: curves of this benchmark).
  * The best single number of bins escapes a steep step by luck. At $n=10^5$ and $F=10$ it costs $1.6\,V_n$, a typical number $6.9\,V_n$ (**Computer-assisted**).
* **Should lose.** Every rule with equal bins, also with the best number. Dyadic trees lose at most 20 percent at $n=10^5$ to bumps up to $F=10$, but up to 30 percent to steep steps.
* **Moves along.** $\Theta$ falls from $2.06$ to $1.38$ for bumps and grows from $0.89$ to $1.15$ for steps. For bumps $u$ grows from $1.3$ to $5.6$ and $\rho$ falls from $0.83$ to $0.59$, since a bump with a large $F$ is high. So AIC loses there for a second reason, see [`equal-choice`](equal-choice.md). For steps both move by at most 10 percent.
  A bump of mass $m$ has $F$ of at most about $1.2\,m^{-2/3}$, so its mass has to fall, from $0.29$ to $0.0033$.
