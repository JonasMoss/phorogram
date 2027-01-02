# The open problems, explained

*Written by an AI agent. No human has read this.*

The [survey](survey.md#nine-open-problems) ends with nine open problems, in a few lines each. Here they are explained at length: what the question is, the ways to make it precise, what is known, and why it is hard. So far this covers problems 1 and 8. The others are added as they are discussed.

## 1. The cost of not knowing the slope

### The question

For one fixed density this cost is zero to first order. A pilot learns the slope $f'$ from many natural lengths, and then the rule has the constant $C$ of the oracle. But this uses that $f$ is fixed: once $n$ is large, the slope hardly changes over many natural lengths. What if it may change from one natural length to the next?

**Setting.** Let $f$ be increasing, positive and $C^1$ on $[0,1]$. Let $\mathcal N_n(f,B)$ be all increasing densities $g$ with $|g-f|\le Bn^{-1/3}$ everywhere. Over one natural length $f$ rises by about $n^{-1/3}$. So $g$ can be a staircase around $f$ with steps a few natural lengths long, and the sample hardly tells it from $f$. For a rule put
$$
\text{worst case}=\lim_{B\to\infty}\limsup_{n\to\infty}\ \sup_{g\in\mathcal N_n(f,B)}\frac{n^{2/3}\,\mathbb E_gL}{J(f)} .
$$
We divide by $J(f)$ and not by $J(g)$, which is $0$ for a staircase.

**In the local model** this has no $n$ and no $f$. One sees $Y(t)=\int_0^tg+W(t)$ with $g$ increasing and close to the line $g(t)=t$, and pays the loss per unit of length. So each rule has two numbers:

| | $g$ is the line | Worst staircase tried |
|:--|--:|--:|
| Oracle, $g$ known | 0.22 | 0.3 |
| A pilot with a long window | 0.22 | no bound |
| Taut string | 0.664 | 0.885 |
| Any histogram from the data | tends to 0.22 | at least about 0.75 |
| Any estimator from the data | tends to 0 | at least 0.73 |

(**Simulation**, except 0.664 and the limits, [details](notes/string-optimality.md#1-the-answer).) In Lean the last entry has the lower bound $0.34$ ([Theorem 9.2](survey.md#five-limits)).

### Ways to read it

| | Question | Status |
|:--|:--|:--|
| A | What is the least worst case, for histograms or for any estimator? | Between about $0.75$ and $0.885$ for histograms, by simulation |
| B | Can one rule have the best worst case and also the constant $C$ at every fixed $f$? | Conjecture: yes, at least with the worst case of the string |
| C | Who should be the yardstick: $J(f)$, or the oracle at $g$? | At the worst staircase tried the oracle has $0.3$, so the string has about three times its loss, as on a line |
| D | What if the direction of $f$ is not known either? | For $\mathcal N_n$ with waves in place of steps nothing is known here beyond [Theorem 4.3](survey.md#what-is-impossible) |

**A is a minimax problem for one Gaussian model.** It is like estimating an increasing function in white noise, with a sharp constant. What makes it hard is that the worst prior over increasing $g$ is not known. Equal steps of about three natural lengths are the worst we tried. With random places of the steps one gets the lower bound $0.73$.

**B asks for a rule that notices.** An idea: cut the axis into long blocks, and test in each whether the data fit a line. If they do, take the best bins for that line. If not, take the string. Small departures that the test misses should cost little. Large jumps in a block are not worked out ([note](notes/string-optimality.md#5-open)).

### The link to the slope

For a fixed $f$ a rule matches the oracle only if its histogram fits the right slope: $f'$ can then be read off the histogram ([Theorem 4.5](survey.md#a-sharp-histogram-knows-the-slope)). So to match the oracle is to know the slope, as precisely as a natural length can feel it. Problem 1 asks what happens when nobody can know it.

The mechanism is the same. Take two densities $g_0$ and $g_1$ with mean $m$, and let $d(g)$ be the least distance from $g$ to a histogram of the sample. For every histogram $H$ of this sample
$$
\bigl(\|H-g_0\|^2-d(g_0)^2\bigr)+\bigl(\|H-g_1\|^2-d(g_1)^2\bigr)\ \ge\ 2d(m)^2+\tfrac12\|g_0-g_1\|^2-d(g_0)^2-d(g_1)^2\ \ge0
$$
(**Paper**, by the parallelogram law). So if the middle expression is large, no histogram is near the best for both. It remains to know whether the sample can tell $g_0$ from $g_1$.

* *Fixed $f$.* The slopes vary slowly. The middle expression is of order $n^{-2/3}$ if they differ. But the sample does tell them apart, over many natural lengths. So there is a good rule, and it must have learned the slope.
* *Near $f$.* $g_0$ and $g_1$ may differ in each natural length on its own. There the sample gives only a hint. Every rule is then wrong in a fixed part of the natural lengths, and pays at first order. This is the idea of [Theorem 4.3](survey.md#what-is-impossible).

Two things do not carry over. Theorem 4.5 needs slopes that vary slowly, and a staircase has none. And it measures the excess over the oracle at $g$, while problem 1 measures the loss itself. This is reading C, and it may be the better question: what is the least worst *excess* over the oracle? By the inequality this is the cost of guessing between slopes.

### Why it matters

It is the question of how good the taut string is. At a fixed smooth density it has three times the loss of a pilot rule, and looks poor. But near an increasing $f$ its worst case seems to be about $0.885$, and that of any histogram rule at least about $0.75$ (**Simulation**). So no other histogram rule improves the worst case by more than about 15 percent. Pilots with long windows are the opposite: as good as the oracle when $f$ is smooth, and without any bound when it is not. So the two constants $0.22$ and $0.664$ do not say which rule is better. They answer different questions.

### What is hard

The lower bound needs a prior, and the upper bound needs the worst $g$ for a rule. For the string even the second is open: that equal steps are its worst case is a conjecture. A first step would be a proved bound for the string, $n^{2/3}\,\mathbb E_gL\le U\,J(f)$ for all $g\in\mathcal N_n(f,B)$ with some explicit $U$.

## 8. How large must $n$ be?

### The question

[Theorem 3.1](survey.md#3-the-oracle-after-the-data) says $n^{2/3}\,\mathbb EL_*\to CJ$ for the least loss $L_*$ of a histogram after the data, with $C\approx0.220$. It does not say how fast. So strictly it says nothing about $n=500$.

There are five ways to make the question precise:

| | Question | What it would tell us | Status |
|:--|:--|:--|:--|
| A | Is $n^{2/3}\,\mathbb EL_*=CJ+D(f)n^{-1/3}+o(n^{-1/3})$, and what is $D(f)$? | The next term, and when the limit is good | Open. Simulations agree |
| B | Is $\lvert n^{2/3}\,\mathbb EL_*-CJ\rvert\le K(f)n^{-\gamma}$ with a $K(f)$ one can compute? | A guarantee for a given $n$ | Open. A rate without explicit $K$ is known |
| C | How far is the loss of one sample from its mean? | What holds for my data | Order $n^{-1/6}$ in relative terms, by simulation and a heuristic |
| D | For which $f_n$ that change with $n$ does the limit still hold? | What "large" means | Heuristic: many natural lengths |
| E | From which $n$ is one rule better than another? | Which rule to use | Simulation only |

### What it looks like

**Simulation** for $f=\frac12+x$, where $CJ=0.218$ and $C_{\rm fix}R^{1/3}=0.826$ ([code](sim/finite-n/oracle.cpp), [output](sim/finite-n/output.txt)):

| $n$ | $n^{2/3}\,\mathbb EL_*$ | SE | $n^{1/3}\bigl(n^{2/3}\,\mathbb EL_*-CJ\bigr)$ | SD of $L_*$ over its mean | Equal bins, best number before the data |
|--:|--:|--:|--:|--:|--:|
| 30 | 0.097 | 0.0004 | $-0.37$ | 1.02 | 0.503 |
| 100 | 0.127 | 0.0006 | $-0.42$ | 0.98 | 0.614 |
| 300 | 0.150 | 0.0009 | $-0.45$ | 0.87 | 0.670 |
| 1000 | 0.172 | 0.002 | $-0.45$ | 0.74 | 0.723 |
| 3000 | 0.185 | 0.003 | $-0.48$ | 0.62 | 0.751 |
| 10000 | 0.194 | 0.005 | $-0.51\pm0.11$ | 0.49 | 0.775 |
| $\infty$ | 0.218 | | | 0 | 0.826 |

The last column is computed, not simulated. Edges lie at observations or on a grid. A finer grid lowers the loss by about 1 percent at most.

* The limit is too pessimistic for this density. The true losses are lower.
* Hindsight is worth more at small $n$: a factor of $4.2$ at $n=1000$, against $3.8$ in the limit.
* The fourth column is nearly constant. This is what A predicts, with $D(f)\approx-0.45$. Then the limit is within 10 percent from about $n=10^4$, and within 1 percent from about $n=10^7$.

### A. The next term

The natural sample size is not $n$ but the number of natural lengths, $\Lambda=n^{1/3}\Theta$. For $f=\frac12+x$ it is only 10 at $n=1000$. The limit is a mean over many natural lengths. So one expects corrections of relative order $\frac1\Lambda$, which is $n^{-1/3}$. There are at least three (**Conjecture**):

* *The ends.* The bins at $0$ and $1$ cannot reach across. This changes the cost by a fixed amount at each end.
* *The total mass is known.* All counts add up to $n$, so the noise is a Brownian bridge and not a Brownian motion. For $k$ equal bins fixed before the data this is simple:
$$\mathbb EL=\int(f-\bar f_k)^2+\frac kn-\frac1n\int\bar f_k^2,$$
  where $\bar f_k$ has the averages of $f$ on the bins. So it gives exactly $-n^{-1/3}\int\bar f_k^2$ in the scaled loss.
* *Counts are not normal.* A natural length holds about $n^{2/3}$ observations. The skewness of such a count is of order $n^{-1/3}$, and a minimum over partitions can feel it.

For equal bins nothing else of this order is left if $f$ is smooth, up to the rounding of $k$. For $\frac12+x$ this is $D=-\int f^2=-1.08$, which agrees with the last column. For free bins we have no formula for $D(f)$. The ends should give a fixed number times $f(0)+f(1)$, since a natural length at $x$ counts $\frac{f(x)}n$. The other two are harder, since the best partition depends on the noise.

**Equal bins: there the next term is known.** Let someone with the density and the sample choose the best number $m$ of equal bins. Write $R=\int f'^2$. If $f$ has two bounded derivatives and is not constant, then
$$
n^{2/3}\,\mathbb E\inf_mL_m=n^{2/3}\inf_m\mathbb EL_m-E(f)\,n^{-1/6}\sqrt{\log n}\,(1+o(1)),\qquad E(f)=\Bigl(\tfrac13\int f^2\Bigr)^{1/2}\Bigl(\frac R6\Bigr)^{1/6}
$$
(**Lean**, [`hindsight_unit`](lean/RegularSecond/Noise/Main.lean), [Theorem 1 of the entry](entries/regular.md#what-hindsight-gains)). The first term on the right tends to $C_{\rm fix}R^{1/3}$. We even know how much of the second term a rule gets: it is the [share](entries/regular.md#one-number-describes-a-rule) $\rho$, which is $-\frac12$ for AIC with likelihood loss.

*Why is that term larger than $n^{-1/3}$?* With equal bins there is one choice for the whole interval. The noise of the loss is of relative order $n^{-1/6}$, as in C. Choosing the best of many grids moves the mean by this much, times $\sqrt{\log n}$. With free bins a choice is made in each natural length. There the gain from noise is of first order, and is already in $C$. What is left is the sum over many stretches, whose noise averages out in the mean. So for free bins we expect the smaller order $n^{-1/3}$ (**Conjecture**).

*A question for rules.* Is there a share for free bins too? A rule with the limit $CJ$ has its own next term. For a pilot it comes from the error of the pilot, and is probably of a larger order than $n^{-1/3}$. So the second order would rank the rules that are equal at first order, as it does for equal bins.

### B. A bound with a constant

This is the only form that answers the question for a given $n$. What is known: if $f$ and $|f'|$ are bounded away from $0$ and $f'$ is Lipschitz, the error is $O(n^{-1/6}\sqrt{\log n})$ (**Paper**, [Proposition 3](simplify/other-views.md#a-rate-in-theorem-31), checked by a second AI agent). Its constant is not explicit. The table suggests that $\frac16$ is not the right exponent, and $\frac13$ is.

*What stands in the way.* For one fixed partition the error is easy to bound. But $L_*$ is a minimum over all partitions. Some have very short bins, which fit chance clusters. The proof forbids them, and pays for it with the exponent. All other steps allow $n^{-1/3}$ up to a logarithm ([details](reviews/views-referee.md#what-limits-the-exponent)). What is missing is a bound on how much the very short bins can add up to.

### C. One sample

A and B are about the mean. But one has one sample. By the picture of section 1 the loss is a sum over about $\Lambda$ nearly independent stretches. So its standard deviation over its mean should be of order $\Lambda^{-1/2}$, which is $n^{-1/6}$ (**Conjecture**). In the table this ratio times $n^{1/6}$ is $2.3$ from $n=300$ on. So at $n=1000$ the loss of one sample is typically off by three quarters of the mean, and at a million still by about a quarter. For a single data set this matters far more than $D(f)$.

### D. What "large" means

Let $f_n$ change with $n$, for example $f_n=1+\varepsilon_n(x-\frac12)$. When is $n^{2/3}\,\mathbb EL_*\approx CJ(f_n)$ still true? The number of natural lengths is about $(n\varepsilon_n^2)^{1/3}$. If it tends to $0$, formula (1) is [far too large](survey.md#five-limits). If it tends to infinity, we expect the limit to hold (**Conjecture**).

So "large $n$" should mean "many natural lengths". This also says what can go wrong locally: where $f$ is nearly flat, the limit sets in late. But such places also count little in $J$.

### E. Comparing rules

Perhaps the limit of each rule is far away, but their order is right much earlier. For $\frac12+x$ the oracle with free bins beats equal bins at every $n$ in the table. With real rules this is not so clear. A pilot has the limit $CJ$, but at $n=125$, $500$ and $2000$ its loss was $2.65$, $1.84$ and $1.46$ times that of the oracle ([section 4](survey.md#4-a-pilot-picks)). The oracle is ahead of equal bins by a factor of about $4$, so there is room. Here the error comes from the pilot, and has [its own rate](entries/attainment.md#finite-samples-and-open-questions). It is not the error of Theorem 3.1.

### What to ask

We would put the problem as A: **does the expansion hold, and what is $D(f)$?** A first step is the local model, a line plus Brownian motion on $[0,T]$, where only the ends are left. There the least cost is $CT+O(1)$. Does the $O(1)$ converge?
