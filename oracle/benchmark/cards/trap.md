# `trap`

Here $f$ changes with $n$. These densities are marked `special`. They are used only if asked for, each at its own $n$ only, and they enter no average. **The result of a rule is its worst loss over the family at that $n$.** One member alone proves nothing.

* **Question.** How much does any rule lose where the sample cannot show what the best cuts depend on?
* **Factor.** $n$ and the member. The families:

| Family | Members at each $n$ | $n$ | The theorem |
|:--|:--|:--|:--|
| `pair` | $1\pm b_n(x-\frac12)$ with $b_n=n^{-3/4}$ | all nine | [Theorem 4.4](../../survey.md#what-is-impossible): over the two, the worst ratio of the mean loss to that of the best histogram for the sample is at least $5-o(1)$ for every estimator. One bin reaches $5$ |
| `waves` | $1$ plus tents of slope $\pm4$, one up and one down in each block of about $3.5$ natural lengths. A fixed pattern of signs, and its opposite | all nine | [Theorem 4.3](../../survey.md#what-is-impossible): for each rule and large $n$ some density with slope at most $4$ and $f\ge\frac12$ costs the factor $1+c$, with one $c>0$ |
| `stairs` | close to $\frac12+x$. In each block of about $1.86$ natural lengths all of the rise is in one ramp, $4$ percent of the block wide, at one of five places. Five members, each place once in each block | $10^3,10^4,10^5,10^6$ | [Theorem 9.2](../../survey.md#five-limits): for large $n$ and each estimator some density within $An^{-1/3}$ of $\frac12+x$ costs at least $0.34\,J(\frac12+x)\,n^{-2/3}$ |

* **What the small families do not prove.** Theorems 4.3 and 8.5 are about all combinations of signs or places, here up to $2^{72}$ and $5^{55}$. A rule built for our two or five members could learn the pattern. For a rule that decides locally, the mean over our members stands for the mean over all. Only `pair` is the family of its theorem. There the theorem is a limit, and $\sqrt n\,b_n$ falls from $0.32$ at $n=10^2$ to $0.03$ at $10^6$.
* **Held fixed.** `waves`: $J=2.52$, $F=1$, $\Theta=2.5$ at every $n$, and $f\ge\frac23$. `stairs`: $|f-\frac12-x|\le2.1\,n^{-1/3}$, and $f$ never falls.
* **Control.** None inside. Compare with the uniform density and with $\frac12+x$, which each family approaches.
* **Expected.** From the curves (**Computer-assisted**):
  * `pair` and `waves`: even with $f$ known no partition fixed before the data beats one bin. $V_n=E_n$ is the loss of one bin, $b_n^2/12$ for the pair, and $0.24$ to $0.32$ times $Jn^{-2/3}$ for the waves.
  * `stairs`: $V_n$ is $0.36$ to $0.56$ in units of $J(\frac12+x)n^{-2/3}$, below the $0.83$ for $\frac12+x$ itself, as $f$ has few steps. Equal bins have $0.9$ to $1.15$.
* **Should lose.** Every rule. In `pair` a rule loses more than the factor five if it ever cuts for noise. In `stairs` the distance $\int(f-\frac12-x)^2$ is $0.6$ to $0.85$ in the same units. So a pilot that smooths over many natural lengths is as bad as this, and rules with pilots should lose to the [taut string](../../entries/taut-string.md#4-the-string-as-a-pilot).
* **Moves along.** $F=8.6$ in `stairs`, from the steep ramps.
