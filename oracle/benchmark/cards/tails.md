# `tails`

* **Question.** How does the number of bins depend on the tail, when the loss does not?
* **Factor.** The tail. Power tails $x^{-1-a}$ with $a=1,\frac14$, then $\frac1{x\log^px}$ with $p=4,2,\frac32,\frac54$.
* **Families.** `half-line`: a half-normal body with probability $0.7$ and the tail part with $0.3$. `line`: the same with a normal body and both tails. `named`: the Cauchy density, Gamma with shape $0.7$, and $\frac{p-1}{x\log^px}$ alone with $p=\frac54$, shifted to start at $0$.
* **Held fixed.** In the two families $F=1.28$ and $J=0.5$, by the scale of the tail part and of the whole. So the curves of all levels agree: at each $n$, $V_n$ and $E_n$ vary by at most 3 percent within a family.
* **Control.** An exponential tail, and a lighter one.
* **Range of $n$.** All for the loss. For the number with $p\le\frac32$, see *Doubles*.
* **Expected.**
  * *Loss.* The oracle has $CJn^{-2/3}$ at every level, without a condition on the tail ([`unbounded`](../../entries/attainment.md#5-tails-and-jumps)). $V_n/(0.8255Jn^{-2/3})\to1$ is a **Conjecture** on these domains, and is $0.98$ to $0.99$ at $n=10^6$ (**Computer-assisted**: curves of this benchmark).
  * *Number.* It is $\kappa n^{2/3}B$ if $B<\infty$, that is for all power tails and for $p>\frac32$, and it has order $n^{1/p}$ for $1<p<\frac32$ ([table and Theorem 3](../../entries/best-partition.md#1-the-number-of-bins)). $B$ grows from $1.5$ to $2.4$ on the half-line and from $1.9$ to $3.0$ on the line, and is infinite for $p\le\frac32$. So power tails hardly matter.
  * *Spread.* The standard deviation is $\sqrt{vn}$ at every level ([Theorem 4](../../entries/best-partition.md#3-how-random-the-number-is)).
  * *Contents.* The shares are Borel for $p\ge\frac32$ and another law for $p<\frac32$ ([Theorem 3](../../entries/best-partition.md#2-what-is-in-the-bins)).
* **Should lose.** Rules that put a grid on the range of the sample, or scale by its standard deviation.
* **Moves along.** $\Theta$, from $3.2$ to $7.1$ on the half-line, and infinite for $p\le3$. In `named`, $F$ is $1.19$ for Cauchy and $3.4$ for the log tail. The Gamma density has $J=\infty$ from its pole, and is there because its number of bins still has the usual law.

**Doubles.** Quantiles of a log tail beyond $e^{700}$ (times the scale) are cut there. The share of a sample that is cut, all at one point:

| $p$ | $4$ | $2$ | $\frac32$ | $\frac54$ | $\frac54$ alone |
|:--|--:|--:|--:|--:|--:|
| Share cut | $10^{-9}$ | $0.0004$ | $0.011$ | $0.058$ | $0.19$ |
| Share of the predicted bins that is left, $n=10^2$ | $1$ | $1$ | $0.96$ | $0.82$ | $0.69$ |
| The same, $n=10^4$ | $1$ | $0.99$ | $0.85$ | $0.54$ | $0.36$ |
| The same, $n=10^6$ | $1$ | $0.97$ | $0.66$ | $0.28$ | $0.18$ |

*The prediction is the formula of Theorem 3 with $\rho_0(t)=\min(1,0.52\,t^{-1/3})$, a guess between its two known ends. Half-line, and the density alone.*

The loss does not notice the cut, unless a rule puts a short bin on the tied observations. But for $p<\frac32$ the order $n^{1/p}$ comes from places that a double cannot hold. So counts from samples in doubles are too low there, and say nothing against the theorem. A study of the number has to work with $\log x$ far out. Variances and squares overflow on these samples.
