# `roughness`

* **Question.** Do the best bins notice how rough $f$ is, as long as $p^*>\frac23$? What do equal bins notice?
* **Factor.** $p^*=\sup\{p:V_p(f^2)<\infty\}$, from $5$ down to $0.7$.
* **Families.** `cusp`: a two-sided spike $1-d^e$ with $p^*=\frac1{1-e}$. `zero`: $f=0$ at one point, like $d^e$ with $p^*=\frac1{1-2e}$. `jump`: `saw`, with $p^*=1$. `pole`: $d^{-\beta}-1$ with $p^*=\frac1{1+2\beta}$, shared with `poles`. `zigzag`: endless zigzags of infinite variation around a constant.
* **Held fixed.** $V_n=0.005$ at $n=10^4$. All rough points are at $\frac1{\sqrt2}$, and the cusps, the jump and the poles have the same width and the same line below. The weight of the spike is solved for. For zeros it is the shape away from the zero, and for zigzags the height of the swings.
* **Control.** `tent` and `zero-inf`, a kink and a zero with exponent $0.6$. Both are in $H^1$ with $p^*=\infty$.
* **Range of $n$.** All. The ratio of $V_n$ to its limit is within 20 percent of $1$ from $n\approx3200$ on for cusps, zeros and the jump. For poles this takes $n\approx3\cdot10^4$ at $\beta=0.05$, $3\cdot10^5$ at $0.15$, and more than $10^6$ at $0.2$. For zigzags the limit is out of reach: at $n=10^6$ the ratio is $0.51$, $0.38$ and $0.14$ for $p^*=0.9,0.8,0.7$.
* **Expected.**
  * For $p^*>\frac23$ free bins have the limit $0.8255\,Jn^{-2/3}$, with no sign of $p^*$ in it ([Theorem 1](../../entries/roughness.md#1-the-limit-on-the-class), **Lean**).
  * Equal bins do not go by $p^*$ but by the exponent $e$ of $f$ itself. A typical grid has the exponent $\frac{1+2e}{2+2e}$ for $e<\frac12$. For poles, $e=-\beta$, this is the exponent in [Theorem 7](../../entries/roughness.md#4-the-rate-for-every-tame-density) (**Lean**, for the best number of bins). For one jump, $e=0$, it is [$\frac12$](../../entries/roughness.md#2-the-usual-classes-are-steps-on-one-scale) (**Paper**). For cusps and zeros it is a **Conjecture**. Between $n=10^5$ and $10^6$ the curves agree with it to $0.03$.
  * So $E_n/V_n$ is not ordered by $p^*$. At $n=10^5$ it is $8.4$ for the jump ($p^*=1$) and $3.5$ for the pole with $p^*=0.77$.
* **$p^*$ and $H^1$ are two different things.** `spike-4` is in $H^1$ with $p^*=4$. `zero-5` has the larger $p^*=5$ and is not in $H^1$. From $n=10^4$ to $10^6$ the price $E_n/V_n$ stays at $1.15$ and $1.13$ for the first, and grows from $1.7$ to $2.1$ for the second. `zero-2` and `spike-2` have the same $p^*$, and their prices at $10^6$ are $2.6$ and $1.3$.
* **Near misses.** Poles of order $\frac14$ and $0.35$ break $p^*>\frac23$. Then $J=\infty$ and the rate is lost.
* **Should lose.** Equal bins at every row with $f\notin H^1$. Rules that estimate a slope, such as [the pilot rules](../../entries/attainment.md#5-tails-and-jumps), at the jump and at the poles.
* **Moves along.** $J$ is $2.9$ to $3.3$ for cusps, zeros and the jump, but $3.5$ to $5.7$ for the poles and $8.4$, $11.6$ and $34.8$ for the zigzags: their limits come late, so the same $V_n$ needs a larger $J$. For zeros $E_n/V_n$ is $1.5$ to $1.7$ already in the control, which has $F=2.0$. So compare each zero with its control.
* **The cut.** Zigzags are cut at $2000$ pieces on each side. With $4000$ pieces $V_n$ changes by less than $10^{-4}$ of itself up to $n=10^6$.
