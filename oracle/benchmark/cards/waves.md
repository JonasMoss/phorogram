# `waves`

* **Question.** What if $f$ has many high modes of one kind, and they are in step with the grid of a rule, or just out of step?
* **Factor.** The number $k$ of modes, from $2$ to $32$, and the shift.
* **Families.**
  * Exact waves $1-0.8\cos(2\pi(kx+s))$. `in step`: $s=0$, $k$ a power of two. `shifted by a quarter`: $s=\frac14$. `general shift`: $s=\frac1{\sqrt2}$. `not dyadic`: $k=3,5,11,23$.
  * Not exact waves. `uneven`: bumps whose widths and heights vary up to threefold. `chirp`: bumps that get narrower, sixfold in all. `fading`: heights that fall tenfold. `tilted`: a wave on a steep line. `half-line` and `line`: uneven bumps under an exponential and under a normal curve.
* **Held fixed.** The exact waves go from $0.2$ to $1.8$ for every $k$, so the modes stay clear. That is the difference from [`turns`](turns.md), where more modes are fainter ones, and from [`hidden`](hidden.md), where the wave is a local ripple. The shift changes nothing that the theory sees: $J$, $\Theta$, $F$, $u$ and $\rho$ are the same for all shifts.
* **Control.** The other shifts at the same $k$.
* **Range of $n$.** All. Every wave is worth many bins at $n=10^4$: one bin costs $10$ to $100$ times $V_n$ there.
* **Expected.**
  * A least squares spline on $q$ equal cells cannot see the waves `in step` if $q$ divides $k$, since each cell then holds whole waves, and $\cos$ is orthogonal to $1$ and $x$ there. At $q=2k$ it sees $96/\pi^4\approx98.5\%$ of them ([note](../../notes/linear-time-benchmarks.md#an-exact-explanation-for-waves)). Shifted by a quarter they are hidden at $q=2k$ as well, except near the two ends: each node is then a zero of the wave, so the wave is odd around the node and the hat function is even (**Paper**, both).
  * The mean squared error of the spline pilot of [Theorem 4.2](../../survey.md#4-a-pilot-picks), with the best number of cells it may have, in units of $V_n$ (**Computer-assisted**: exact means with $f$ known, `python3 cards.py waves`):

    | $k$ | $n$ | in step | quarter | general | one bin |
    |--:|--:|--:|--:|--:|--:|
    | 8 | $10^4$ | 0.47 | 22 | 21 | 24 |
    | 16 | $10^5$ | 1.05 | 65 | 61 | 68 |
    | 32 | $10^5$ | 44 | 43 | 43 | 44 |

    So the same wave is easy or invisible, depending on its place. With `uneven` bumps the error is $5$ for $k=8$ and $37$ for $k=16$ at $n=10^5$.
  * For each fixed $f$ the pilot finds the wave in the end (Theorem 4.2, **Lean**). Here it needs $q>2k$, and it may have at most $n^{1/3}$ cells. A rule that looks at the data at the scale of a natural length has no such trouble.
  * For dyadic bins it is the other way round at small $n$. Shifted by a quarter, each high and each low half-wave fills a dyadic cell, so few bins do the work. With $16$ modes at $n=10^3$, $D_n/V_n$ is $1.08$ there and $1.38$ `in step`, and with $32$ modes $1.00$ and $1.52$. From $n=10^4$ on the shifts are within a few percent of each other (**Computer-assisted**: curves of this benchmark).
* **Should lose.** Pilots on few equal cells, at $k\ge\frac14n^{1/3}$ and out of step. CART and every tree that stops at the first useless cut: with many equal modes one cut gains almost nothing.
* **Moves along.** $J$ and $\Theta$ grow like $k^{2/3}$. $F$ is $1.15$ for all exact waves, and $1.30$ to $1.39$ for the `chirp`.
