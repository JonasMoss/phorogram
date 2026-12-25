# The taut string as a pilot

*Simulations and heuristics. The only proof is that of the Proposition at the end. It uses a mixing property of the string that is known from the literature and was not checked here, and it has not been refereed.*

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

## Rules without a width: chords over $k$ bins

Let the string have knots $x_0<\dots<x_J$. Take the slope of $S$ over each run of $k$ bins, put it at the midpoint of the run, and join the points by straight lines. Shorter runs are used at the two ends. This is the pilot, and the best histogram is fitted to it. The lines through the midpoints in the table above are the case $k=1$. No width appears: the string sets the length and $k$ is a count.

**Local model** (loss per unit length, observed $W(t)+t^2/2$, grid step $0.02$, 1000 runs, standard errors at most $0.005$):

| | loss |
|---|---|
| String | 0.660 |
| $k=1$ | 0.475 |
| $k=2$ | 0.412 |
| $k=4$ | 0.333 |
| $k=8$ | 0.275 |
| $k=16$ | 0.254 |
| Oracle on this grid | 0.248 |

So the constant falls with $k$ towards that of the oracle, and there is no best fixed $k$ in the local model.

**Using the fitted histogram as the next pilot does not help.** With $k=1$ the loss goes from 0.475 to 0.462 after one round and 0.458 after four. With $k=3$ it goes from 0.366 to 0.359. The histogram confirms the pilot that it was fitted to. The gain has to come from averaging over more data.

**Samples.** Same densities and scaling as above. The runs stop at the bins where the string has a peak or a dip, as they do at the ends.

| | one peak | two peaks | uneven peaks |
|---|---|---|---|
| $k=1$, $n=10^5$ | 0.51 | 0.56 | 0.58 |
| $k=4$, $n=10^5$ | 0.39 | 0.45 | 0.48 |
| $k=8$, $n=10^5$ | 0.35 | 0.42 | 0.47 |
| $k=16$, $n=10^5$ | 0.37 | 0.46 | 0.54 |
| Kernel by cross-validation, $n=10^5$ | 0.31 | 0.33 | 0.34 |
| $k=1$, $n=10^3$ | 0.44 | 0.63 | 0.70 |
| $k=4$, $n=10^3$ | 0.35 | 0.66 | 1.50 |
| Kernel by cross-validation, $n=10^3$ | 0.35 | 0.37 | 0.48 |

For a fixed $n$ a large $k$ reaches too far. At $n=10^3$ the uneven peaks do not survive even $k=4$. Without the stop at peaks and dips large $k$ is much worse at small $n$. The balance of noise $1/k$ against curvature suggests $k\asymp n^{2/15}$, which is $n^{-1/5}$ divided by $n^{-1/3}$. The width has come back as a count, although a count that adapts to the local bins. The tube $n^{-1/2}$ is a choice too. It decides which peaks are seen.

**Proposition (local model).** Let $S$ be the greatest convex minorant of $W(t)+t^2/2$ on the line and $g_k$ the pilot from runs of $k$ bins. Then $\mathbb E(g_k(0)-0)^2=O(1/k)$, and the loss per unit length of the best histogram for $g_k$ is at most $(\sqrt C+O(k^{-1/2}))^2$, with $C$ the oracle's constant.

*Proof.* Subtract the drift. At a knot $S=W+t^2/2$, so the slope over a run $[a,b]$ is $(a+b)/2+(W(b)-W(a))/(b-a)$. The first term is exactly the true slope at the midpoint, and straight lines between midpoints keep it exact. Only the second term is an error. The process of slopes of $S$ minus $t$ is stationary and mixes exponentially fast (Groeneboom), and the lengths of its bins have moments of all orders. So there are $0<c<c'$ such that, except on an event $B_k$ whose probability falls faster than any power of $k$, both runs used at $0$ have length at least $ck$ and lie within $c'k$ of $0$. Off $B_k$ the error is at most $2\sup_{|t|\le c'k}|W(t)|/(ck)$, whose second moment is $O(1/k)$. On $B_k$ the slope over a run lies between the smallest and largest slope of $S$ on it, so $g_k(0)$ has a fourth moment that is polynomial in $k$. By Cauchy and Schwarz this event adds less than any power of $1/k$. For the second claim compare the fit to the oracle through $g_k$ twice, as in [pilot-averaging.md](pilot-averaging.md): the root of the loss is at most the root of the oracle's plus twice the root of the pilot's error, by Minkowski for the mean over a long interval. $\square$

So among rules of this kind the lowest constant is that of the oracle. It is approached by letting $k$ grow, and not reached by a fixed rule as far as the simulations show. For samples one would let $k\to\infty$ slowly. We have not proved the transfer.
