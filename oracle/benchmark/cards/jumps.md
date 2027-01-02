# `jumps`

* **Question.** What do jumps cost free bins, a typical equal grid, and the best equal grid? Does their number matter, or only their size?
* **Factor.** Two arms. The number of jumps: $1,2,4,8,16$. The height of one jump, in units of the noise over one natural length at $n=10^4$: $2$, $3.5$, $6$, $10.5$ and $17.2$. In plain numbers the heights are $0.09$ to $0.69$.
* **Families.** `on a line`: jumps down and up in turn, on the line from $\frac12$ to $\frac32$, so $J>0$. `piecewise constant`: the same jumps and nothing else, so $J=0$. `size`: one jump on the line.
* **Held fixed.** In the number arm the sum of the squared heights is $0.47$ for one jump and $0.64$ to $0.72$ for more, so a typical equal grid has nearly the same bias for two and for sixteen. On the line $J$ is $0.90$ to $1.02$. One jump is at $\frac1{\sqrt2}$. Several jumps are in general position: one in each of $N$ equal cells, moved by the fractional part of the root of a prime.
* **Control.** The line without a jump.
* **Range of $n$.** All. With $16$ jumps of height $0.2$ free bins begin to see them at $n\approx3000$. For piecewise constant $f$ compare losses or exponents, not ratios to a limit.
* **Expected.**
  * Free bins do not notice jumps in the limit ([Theorem 1](../../entries/roughness.md#1-the-limit-on-the-class), **Lean**). At $n=10^5$ the ratio of $V_n$ to its limit is $0.97$ to $1.00$ on all lines. If $f$ is piecewise constant, $N+1$ bins fit it exactly, so $V_n$ has the order $\frac1n$.
  * A typical equal grid has only $n^{-1/2}$ ([entry](../../entries/roughness.md#2-the-usual-classes-are-steps-on-one-scale), **Paper**). It notices the size and not the number. On the line $E_n/V_n$ at $n=10^5$ is $5.2$ to $5.6$ for all five numbers, and it goes from $1.1$ to $5.2$ with the height.
  * The best number of equal bins can fit one jump and keeps $n^{-2/3}$ ([same place](../../entries/roughness.md#2-the-usual-classes-are-steps-on-one-scale), **Paper**). It cannot fit many. On the line $E_n^{\min}/V_n$ at $n=10^6$ is $1.65$, $3.4$, $4.1$, $6.3$ and $6.5$.
  * For $N$ jumps in general position the exponent should be $\frac{N+1}{2N+1}$ (**Conjecture**, from simultaneous approximation of $N$ numbers by fractions). That is $0.67$, $0.60$, $0.56$, $0.53$ and $0.52$. Between $n=10^4$ and $10^6$ the piecewise constant densities have $0.64$, $0.56$, $0.57$, $0.52$ and $0.51$.
* **Near miss.** `jump-and-cusp` has a cusp beside its one jump. The theorem for a typical grid asks for a Lipschitz density away from the jumps.
* **Should lose.** Equal bins with any choice of their number. Dyadic trees at many jumps: on the line $D_n/V_n$ at $n=10^4$ grows from $1.4$ to $3.0$. [Pilot rules](../../entries/attainment.md#5-tails-and-jumps) that smooth over the jump.
* **Moves along.** The height of each jump falls from $0.69$ to $0.20$ as the number grows, and the turns grow with the number. In the size arm $J$ falls from $0.98$ to $0.90$.
