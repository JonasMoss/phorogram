# `domain`

* **Question.** What does it cost not to know where the density ends?
* **Factor.** $r=f(\text{end})/\int f^2$, which has no units: $\frac18,\frac14,\frac12,1,1.3$. Each density comes twice, with its own domain and with the domain $\mathbb R$. The result is the ratio of the two losses of one rule on the same sample.
* **Families.** `wave`: one period of $1-\cos2\pi(x+\phi)$ on $[0,1]$. The shift $\phi$ sets the height of both ends. `fold`: $|N(c,1)|$ on $[0,\infty)$, where $c$ sets the height at $0$. So one family has two jumps on $\mathbb R$, the other has one.
* **Held fixed.** In `wave` all numbers that do not depend on the place: $J$, $\Theta$, $F=1.18$, $B$, $u$ and $\rho$ do not change at all, since the wave only moves around a circle. In `fold` $F$ is $1.12$ to $1.25$.
* **Control.** $r=0$ for the wave, $r=0.001$ for the fold.
* **Range of $n$.** All. At $r=\frac18$ the price shows only from $n=10^5$ on.
* **Expected.**
  * *Oracle.* No price in the limit: with the domain $\mathbb R$ the density has bounded variation, and the limit is $CJ$ in both tracks ([`unbounded`](../../entries/attainment.md#5-tails-and-jumps)). The curves $V_n$ of the two tracks are the same. Only at heights near $0$ is $\mathbb R$ better, by 0.8 percent at $n=100$ for the wave with $r=0$ and by 0.1 percent for the fold with $r=0.001$, since there the outer bins may be left out (**Computer-assisted**: curves of this benchmark).
  * *Equal bins.* With the true domain they keep the rate $n^{-2/3}$ ([Theorem 2.1](../../survey.md#2-the-oracle-before-the-data) on $[0,1]$). With $\mathbb R$ the ends are jumps, and a typical grid has the rate $n^{-1/2}$ (**Paper**, not refereed, [equal bins and one jump](../../entries/roughness.md#2-the-usual-classes-are-steps-on-one-scale)). The price, $E_n$ on $\mathbb R$ over $E_n$ on the true domain (**Computer-assisted**):

| $r$ | $0$ | $\frac18$ | $\frac14$ | $\frac12$ | $1$ | $1.3$ |
|:--|--:|--:|--:|--:|--:|--:|
| `wave`, $n=10^4$ | $1.0$ | $1.1$ | $1.3$ | $2.0$ | $3.7$ | $4.8$ |
| `wave`, $n=10^6$ | $1.0$ | $1.3$ | $2.1$ | $3.9$ | $7.8$ | $10.1$ |
| `fold`, $n=10^4$ | $1.0$ | $1.0$ | $1.2$ | $1.6$ | $3.7$ | $5.4$ |
| `fold`, $n=10^6$ | $1.0$ | $1.2$ | $1.6$ | $3.0$ | $7.6$ | $11.3$ |

* **Should lose.** On $\mathbb R$: equal bins, and a kernel pilot, which [fails at jumps](../../entries/attainment.md#5-tails-and-jumps). Of our rules also the one with a Gaussian kernel.
* **Moves along.** In `fold` $J$ falls from $0.46$ to $0.35$ and $\Theta$ from $3.6$ to $2.1$, in both tracks alike. In `wave` the fits with one or two cuts change, since the peak moves. At $r=1.3$ the limit comes earlier ($V_n/0.8255Jn^{-2/3}=0.86$ at $n=100$, and $0.69$ for smaller $r$).
