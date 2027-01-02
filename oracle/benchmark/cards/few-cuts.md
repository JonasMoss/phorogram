# `few-cuts`

* **Question.** Fit $k$ bins with free cuts, for a small fixed $k$. What happens if another step function is nearly as good as the best one?
* **Factor.** The gap in loss between the best and the second best local minimum, $\Delta$, in standard deviations of the noise that decides between them: $z=\sqrt n\,\Delta/\sigma$ at $n=10^4$, with $z=\frac14,\frac12,1,2,4$. If $a$ and $b$ are the two step functions, $\sigma$ is the standard deviation of $2a(X)-2b(X)$. At another $n$ multiply $z$ by $\sqrt{n/10^4}$.
* **Families.** `rises`, $k=2$: two steep smooth rises at $0.3$ and $\frac1{\sqrt2}$. One cut has to choose. `bumps`, $k=3$: two equally wide bumps at $0.28$ and $\frac1{\sqrt2}$. Two cuts can isolate only one. The dial is the share of the first feature. In both the best cuts are at the second one.
* **Held fixed.** The places and widths. The densities are $C^1$ and positive, and the second derivative of the loss is positive definite at both minima. `python3 series/few_cuts.py` finds all local minima for $k=2,\dots,5$ from a grid of starts.

  | $z$ | 0 | 0.25 | 0.5 | 1 | 2 | 4 |
  |:--|--:|--:|--:|--:|--:|--:|
  | `rises`: $\Delta$ over the least loss | 0 | 0.04 | 0.08 | 0.17 | 0.36 | 0.83 |
  | `bumps`: $\Delta$ over the least loss | 0 | 0.03 | 0.06 | 0.12 | 0.25 | 0.56 |
  | $\Phi(-z)$ | 0.50 | 0.40 | 0.31 | 0.16 | 0.02 | 0.00003 |

* **Control.** The straight line `ramp-s9.6` of `onset`. For each $k\le5$ equal bins are the only local minimum.
* **Near misses.** Each breaks one condition of the theorem. *Ties* at $z=0$ in both families: the best step function is not unique. `level`: two rises so close that they just act as one, so the second derivative is zero at the best cut and the loss grows like the fourth power. `corner`: $f$ has a corner exactly at the best cut. `square`: $f=3x^2$ is zero at an end.
* **Range of $n$.** All, with $z$ rescaled.
* **Expected.**
  * With a unique best step function the extra loss of the fit is about $mn^{-2/3}$, and its training score flatters it by $4mn^{-2/3}$ ([Theorem 6.3](../../survey.md#a-fixed-number-of-fitted-bins), **Lean**). This is a limit for a fixed $f$, so it says little while $z$ is small.
  * At a tie each of the two wins with probability $\frac12$ in the limit ([Theorem 2 of the entry](../../entries/fixed-bins.md#2-one-theorem-for-all-shapes-of-the-loss), **Paper**).
  * In between the second one wins with probability about $\Phi(-z)$ (**Conjecture**).
  * At `level` the error of the cut has order $n^{-1/7}$ and not $n^{-1/3}$ ([the table there](../../entries/fixed-bins.md#2-one-theorem-for-all-shapes-of-the-loss), **Paper**).
* **Should lose.** Nobody, in loss: at small $z$ both choices are nearly as good. Claims about the place of the cuts should fail, and with them error bars from Theorem 1 of the entry.
* **Moves along.** In `bumps` nearly nothing: $J$, $\Theta$ and $F$ stay within 1 percent, and the curves within 7. In `rises` $J$ goes from $0.64$ to $0.68$. The least second derivative at the best cut goes from $7.7$ to $13.3$ in `rises` and from $33$ to $43$ in `bumps`. In `bumps` $V_n$ and $E_n$ hardly see the factor. In `rises` they grow by about 10 percent at $n=10^3$. $G_n$ jumps at the tie in `rises`, since the first greedy cut changes sides: from $z=0$ to $z=\frac14$ the ratio $G_n/V_n$ goes from $1.00$ to $1.10$ at $n=10^3$, and from $1.08$ to $1.01$ at $n=10^{3.5}$.
