# `place`

* **Question.** How much does the place of one rough point matter, for bins that are cut in halves and for equal bins?
* **Factor.** The place: $\frac12$, just beside $\frac12$, $\frac13$ and $\frac1{\sqrt2}$.
* **Families.** `jump, line`: a jump on the line from $\frac12$ to $\frac32$. Its height is $0.8$ at $\frac12$, $0.92$ at $\frac13$ and $0.69$ at $\frac1{\sqrt2}$, since the density has to integrate to $1$. `jump, flat`: the same jump between two constants. `pole`: a pole of order $0.3$, steep to the right only, on the line.
* **Levels beside $\frac12$.** They are set by effect.
  * *Jump:* at distance $\frac1{640}$ and $\frac1{64000}$. A cut at $\frac12$ then misses the jump by a squared bias of $\frac1n$, about the price of one bin, at $n=10^3$ and $n=10^5$.
  * *Pole:* to the left of $\frac12$, so that the piece between the pole and $\frac12$ holds one expected observation at $n=10^2$, $10^4$ and $10^6$. One mirror image to the right.
* **Held fixed.** Everything else. The pole has the same shape and weight everywhere, with $V_n=0.005$ at $n=10^4$. $V_n$ moves by at most $5$ percent for the pole at $n\ge10^3$. For the jump on the line it moves by about $20$ percent, since the line is higher on the right.
* **Control.** The place $\frac12$.
* **Range of $n$.** All. Each level beside $\frac12$ is like $\frac12$ for small $n$ and departs at its own $n$. A distance of $2^{-22}$ would show almost nothing for a jump up to $n=10^6$, so it is left out.
* **Expected** (**Computer-assisted**: curves of this benchmark, where no theorem is named).
  * *Jump, flat.* The best dyadic partition needs a chain of about $\log_2n$ cuts. So $D_n/V_n$ grows like $\log n$: from $4.9$ at $n=100$ to $18.5$ at $10^6$ for $\frac13$. At $\frac12$ it is $1$. Beside $\frac12$ it is $2.2$ at $n=10^3$ and at $10^5$, where the level says so, and $10$ and $13$ a factor of ten later.
  * *Jump, line.* The same chain costs $\frac{\log n}n$, which is small against $n^{-2/3}$. At $n=10^3$ the ratio $D_n/V_n$ is $1.7$ for $\frac13$ and $1.1$ for $\frac12$. At $10^6$ it is $1.14$ and $1.03$.
  * *Best number of equal bins.* On the line it hits $\frac12$ and $\frac13$ ($E_n^{\min}/V_n\le1.02$ from $n=10^3$ on). At $\frac12+\frac1{640}$ the ratio is $4.0$ at $10^6$, more than the $1.65$ at $\frac1{\sqrt2}$.
  * *Pole.* $D_n/V_n$ is largest, compared with the pole at $\frac12$, where the piece holds about one to ten observations: $1.5$ against $1.3$ at $n=10^3$, $1.3$ against $1.1$ at $10^5$, and $1.25$ against $1.1$ at $10^6$. So with $f$ known the place costs little. For rules it may cost more. [Theorem 11](../../entries/roughness.md#a-floor-by-the-crowd) (**Paper**) has the rate at every rational place, with a constant that may be large just beside a dyadic point. It is not known for a one-sided pole at every irrational place.
* **Should lose.** Dyadic trees with a floor on the counts at the poles left of $\frac12$: the top of the pole lies in an interval with few observations. All dyadic trees at a jump between constants.
* **Moves along.** For the jump between constants $V_n$ goes from $0.6$ to $1.1$ times $10^{-4}$ at $n=10^4$.
