# `composite`

* **Question.** What do the rules do when several features come together?
* **Factor.** Six at once. Each has levels, and every possible *pair* of levels of two factors occurs in at least two densities of different families. These are 164 pairs.

| Factor | Levels |
|:--|:--|
| Roughness, by the worst point | in $H^1$. A cusp or zero outside $H^1$. A jump. A pole of order below $\frac14$. A pole of order above $\frac14$ |
| $E_n/V_n$ at $n=10^4$ | up to $1.5$, up to $4$, above |
| $s_n$ at $n=10^4$, the natural lengths per monotone piece | up to $5$, up to $15$, above |
| Flat mass $q$ | $0$, up to $\frac12$, above |
| Place of the rough point in $[0,1]$ | dyadic, other rational, other |
| Tail | bounded domain. Exponential, lighter, or log-normal. Power. Heavier than every power |

* **Families.** A background (constant, sloping, exponential, with a terrace, with a sharp zero, or one of the usual densities with a tail, with or without a plateau), at most one rough feature, and $0$ to $25$ bumps.
* **How they were chosen.** [`series/composite.py`](../series/composite.py) draws 1300 mixtures from short lists of round numbers, with fixed seeds. Then it takes, again and again, the density that helps the most pairs which still lack a second family. That gave 60 densities. Six more were built by hand and one was picked from the pool, for the pairs that were still missing. Only $f$ and its curves were used. [`cover.py`](../cover.py) checks the pairs.
* **Pairs that are left out.** A place needs a rough point in $[0,1]$. Poles on unbounded domains have no limit theorem here. All other pairs are possible.
* **Control.** None. These densities are no experiment: several things move at once. Use them to see if what the other problems show still holds.
* **Expected.** The limit theorems hold for each of them, so $V_n$ tends to $0.8255Jn^{-2/3}$ if $J<\infty$ (**Conjecture** on unbounded domains).
  The onsets run from $n=100$ to above $10^6$. $E_n/V_n$ at $n=10^4$ runs from $1$ to $23$. About half of the densities are above $3$, and five above $8$ (**Computer-assisted**: curves of this benchmark).
* **Should lose.** Equal bins at most of them. The taut string at those with $12$ or $25$ bumps. Pilots with one smoothness everywhere wherever a narrow feature stands on a wide background.
