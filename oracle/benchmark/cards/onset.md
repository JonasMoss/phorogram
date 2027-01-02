# `onset`

* **Question.** How many natural lengths does a monotone piece need before the loss is near its limit?
* **Factor.** $s_n$ at $n=1000$, the number of natural lengths per monotone piece: $0.3,0.6,\dots,18$, and $22.9$. More is impossible with $F=1$, since $\Theta\le12^{1/3}$ for a monotone $f$ with $F=1$.
* **Families.** `ramp`: a straight line. `curved`: a parabola whose slope grows by a factor $5.5$. One `square`: $3x^2$, the extreme case with $F=1$.
* **Held fixed.** One monotone piece, no zeros of $f'$ inside, $F$ between $1$ and $1.1$.
* **Control.** The uniform density, $s_n=0$.
* **Range of $n$.** All.
* **Expected.** $V_n/(0.8255Jn^{-2/3})$ is a function of $s_n$, nearly the same for both families, and below $0.8$ for $s_n\lesssim5$ (**Computer-assisted**: curves of this benchmark). Below $s_n\approx2$ one bin is best.
* **Should lose.** Every rule with a cost for estimating the slope, such as the pilot rules, at small $s_n$. The uniform density punishes each false cut.
* **Moves along.** $\Theta$ and $J$, by definition.
