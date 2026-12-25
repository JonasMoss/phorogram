# The taut string as a pilot

*Simulations and a heuristic. Nothing here is proved.*

The string cannot be improved by adding cuts ([raw-trees.md](raw-trees.md), Theorem 1'). It can still serve as a pilot: throw its cuts away, smooth it, and fit the best histogram to the result. The answer is that this works, but a kernel estimate of the same width does the same job and is a little better.

## Simulations

Loss times $n^{2/3}/\int(f|f'|)^{2/3}$ at $n=10^5$, 100 samples, tube $n^{-1/2}$. All rows but the first two are the best grid histogram fitted to a pilot. Program and all results: [sim/stringpilot](../sim/stringpilot).

| | one peak | two peaks | uneven peaks |
|---|---|---|---|
| Oracle on the grid | 0.27 | 0.28 | 0.30 |
| The string itself | 0.76 | 0.88 | 0.83 |
| Pilot: string, not smoothed | 0.77 | 0.88 | 0.84 |
| Pilot: straight lines through the midpoints of its bins | 0.51 | 0.56 | 0.58 |
| Pilot: string smoothed, width by cross-validation | 0.32 | 0.37 | 0.37 |
| Pilot: kernel estimate, same width | 0.31 | 0.33 | 0.34 |

Standard errors are in `results.csv`. The width is the one that cross-validation picks for the kernel estimate, from seven values. The oracle is above its limit $0.22$ because the grid has only 2048 cells, so differences to the oracle at this $n$ are affected by the grid.

* Without smoothing nothing is gained. The best histogram for the string is close to the string.
* The lines through the midpoints need no width. They remove about a third of the loss, and the constant shows no sign of falling to the oracle's. This is expected, since they average over a fixed number of bins.
* For wide kernels the smoothed string and the kernel estimate have nearly the same loss. For narrow ones they differ, in both directions. At the width chosen by cross-validation the kernel estimate has the smaller mean in 8 of the 9 cases, clearly so for the densities with two peaks. For one peak the two are within about one standard error of each other.

## Why the two agree

Let $S$ be the string with the observed shares at its knots and $D=S-F_n$. The two pilots differ by $K_h'*D$, whose $L^2$ norm is at most $C\|D\|_2/h$.

* Where $f$ is strictly monotone, $D$ is of order $n^{-2/3}$.
* In the bin at a smooth mode, of length about $n^{-1/6}$, $D$ is of order $n^{-1/2}$. This contributes $n^{-7/12}$ to $\|D\|_2$.

So the difference is $O(n^{-7/12}/h)$, and it is $o(n^{-1/3})$ when $h\gg n^{-1/4}$. That holds at the usual width $n^{-1/5}$. By the [theorem on pilots](pilot-averaging.md) the smoothed string would then be sharp whenever the kernel estimate is, but only because it *is* the kernel estimate to the order that matters. The rates for $D$ are heuristic here.

What the string does itself is to find the peaks and dips and to choose bins of the right order with no width. The oracle's constant needs averaging over many bins, and so a width that the string does not supply.
