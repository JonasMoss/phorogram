# The taut string as a pilot

*Simulations and heuristics. The only proof is that of the Proposition at the end. An AI agent refereed a first version and found gaps. The proof below is the repaired one and has not been refereed again. No human has checked it.*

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

So the difference is $O(n^{-7/12}/h)$, and it is $o(n^{-1/3})$ when $h\gg n^{-1/4}$. That holds at the usual width $n^{-1/5}$. By the [theorem on pilots](pilot-averaging.md) the smoothed string would then be sharp whenever the kernel estimate has error $o(n^{-2/3})$, but only because it *is* the kernel estimate to the order that matters. The rates for $D$ are heuristic here.

What the string does itself is to find the peaks and dips and to choose bins of the right order with no width. The oracle's constant needs averaging over many bins, and so a width that the string does not supply.

## Rules without a width: chords over $k$ bins

Let the string have knots $x_0<\dots<x_J$. Take the slope of $S$ over every run of $k$ consecutive bins, so that each run is the one before moved by one bin, put it at the midpoint of the run, and join the points by straight lines. Shorter runs are used at the two ends. This is the pilot, and the best histogram is fitted to it. The lines through the midpoints in the table above are the case $k=1$. No width appears: the string sets the length and $k$ is a count.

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

So the constant falls with $k$ towards that of the oracle, and the simulations suggest that no fixed $k$ is best.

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

**Setting.** Let $X(t)=W(t)+t^2/2$ on the whole line, $S$ its greatest convex minorant, with knots $\dots<x_0\le0<x_1<\dots$, and $g_k$ the pilot from all runs of $k$ consecutive bins. There are no ends. The true slope at $t$ is $t$. For $T>0$ let $\hat h_{T}$ be a histogram on a finite partition of $[0,T]$, with heights $\Delta X/|I|$, whose squared distance to $g_k$ on $[0,T]$ is within $\eta_T=o(T)$ of the smallest possible (chosen measurably).

**Proposition (local model).** $\mathbb E\,(g_k(t)-t)^2=\mathbb E\,g_k(0)^2=O(1/k)$ for all $t$, and
$$C\le\liminf_{T\to\infty}\frac1T\mathbb E\int_0^T(\hat h_T-t)^2dt\le\limsup_{T\to\infty}\frac1T\mathbb E\int_0^T(\hat h_T-t)^2dt\le\Bigl(\sqrt C+2\sqrt{\mathbb E g_k(0)^2}\Bigr)^2,$$
where $C$ is the oracle's constant. So the loss tends to $C$ as $k\to\infty$.

*Proof.* **Stationarity.** $X(t+u)=[W(t+u)-W(u)+t^2/2]+ut+{\rm const}$. Adding a line to $X$ keeps the knots and adds $u$ to every slope. So $g_k(t)-t$ is stationary, and it is enough to look at $t=0$.

**The error of a run.** At a knot $S=X$, so the slope over a run $[a,b]$ is $(a+b)/2+(W(b)-W(a))/(b-a)$. The first term is the true slope at the midpoint, and straight lines between midpoints keep it exact. So $g_k(0)$ is a weighted mean of $(W(b)-W(a))/(b-a)$ over two neighbouring runs, with midpoints $\le0$ and $>0$. The first starts at or left of $0$ and the second ends right of $0$, so all their knots are among $x_{-k},\dots,x_{k+1}$.

**Facts.** Let $V(a)$ be the last minimizer of $X(t)-at$. It is nondecreasing, its values are knots, and each jump is a bin whose slope is the place $a$ of the jump. Let $N(I)$ be the number of jumps with $a\in I$. Constants $c_0,C_0>0$ are absolute.

* (F1) $V(a)-a$ is stationary and $P(|V(a)-a|>r)\le C_0e^{-c_0r^3}$. If $|V(a)-a|>r$ then $|W(a+t)-W(a)|\ge t^2/2$ for some $|t|\ge r$. Sum the bound from reflection over $|t|\in[2^ir,2^{i+1}r]$.
* (F2) $V$ is strongly mixing in $a$, with coefficient at most $C_0e^{-c_0d^3}$ at distance $d$.
* (F3) $N(0,1]$ has moments of all orders, and mean $\lambda\in(0,\infty)$.

(F2) and (F3) are Lemmas 2.7 and 2.8 in Groeneboom, *Vertices of the least concave majorant of Brownian motion with parabolic drift* ([arXiv:1011.0028](https://arxiv.org/abs/1011.0028)). There $\lambda\approx1.328$ in our scaling (Remark 2.6). The referee read these passages.

**Step A: $P(|N(a,a+m]-\lambda m|>\delta m)\le C_{q,\delta}m^{-q}$ for every $q$.** Let $m$ be an integer and take the centred counts on unit intervals. Split them into $\lceil\sqrt m\rceil$ classes by residue. Within a class neighbours are $\sqrt m-1$ apart, so by (F2), (F3) and Davydov's covariance inequality the moment of order $2q$ of the sum over the class differs from the one for independent copies by at most $m^{O(1)}e^{-cm^{3/2}}$. For independent copies it is $O(m^{q/2})$. So each class has norm $O(m^{1/4})$ in $L^{2q}$, and the whole sum $O(m^{3/4})$. Use Markov's inequality with a large $q$.

**Step B: the runs are neither long nor short.** Let $c'=2/\lambda$ and $c=1/(8\lambda)$. Except on an event $B_k$ with $P(B_k)=O(k^{-q})$ for every $q$, the knots $x_{-k},\dots,x_{k+1}$ lie in $[-c'k,c'k]$, and every run of $k$ bins in this interval has length at least $ck$.

*Not long.* Let $T=c'k$ and $r=\sqrt k$. If $V(r)>0$ and $V(T-r)\le T$, every jump in $(r,T-r]$ is a bin inside $(0,T]$. If there are $k+1$ of them, $x_{k+1}\le T$. The mean number is $2k-O(\sqrt k)$, so (F1) and Step A bound the probability of failure. The left side is the same.

*Not short.* A run shorter than $ck$ in $[-T,T]$ lies in one of boundedly many windows $[ick,(i+2)ck]$. By (F1), except with probability $O(e^{-c''k^3})$, all bins in the window have slopes in $((i-1)ck,(i+3)ck]$. The mean number of jumps there is $4\lambda ck=k/2$. So by Step A it holds $k$ jumps with probability $O(k^{-q})$.

**Off $B_k$** the error is at most $2\sup_{|t|\le c'k}|W(t)|/(ck)$, whose second moment is $O(1/k)$. The knots depend on $W$, but the supremum takes care of that.

**On $B_k$.** Let $s=S'$. The error of a run is the mean of $s(t)-t$ over it. With $R=\max(x_{k+1},-x_{-k})$ and $Y=\sup_t|s(t)-t|/(1+|t|)$ this gives $|g_k(0)|\le Y(1+R)$. Since $s$ is the inverse of $V$, (F1) bounds the tail of the stationary process $s(t)-t$. As $s$ is monotone, integer $t$ suffice up to a constant, and $\mathbb EY^p\le C_p\bigl(1+\sum_n(1+|n|)^{-p}\bigr)<\infty$ for $p>1$. The first part of Step B with any $T=u\ge c'k$ gives $P(R>u)\le C_qu^{-q}$, so $\mathbb ER^p=O(k^p)$. By Cauchy and Schwarz $\mathbb Eg_k(0)^4=O(k^4)$, and $\mathbb E\,g_k(0)^21_{B_k}=O(k^2)P(B_k)^{1/2}$, which is smaller than any power of $1/k$. This proves the first claim.

**The loss.** Write $\|\cdot\|$ for the norm on $[0,T]$. For every competing histogram $h$
$$\|\hat h_T-t\|\le\|\hat h_T-g_k\|+\|g_k-t\|\le\|h-g_k\|+\sqrt{\eta_T}+\|g_k-t\|\le\|h-t\|+2\|g_k-t\|+\sqrt{\eta_T}.$$
Take the infimum over $h$, then the norm in $L^2(P)$, and divide by $\sqrt T$. By stationarity $\mathbb E\|g_k-t\|^2=T\,\mathbb Eg_k(0)^2$, and the smallest possible mean loss divided by $T$ tends to $C$ ([brownian-constant.md](brownian-constant.md), section 1). The lower bound is the definition of the smallest loss. $\square$

*The rates.* For the pilot $1/k$ is the right order: in the referee's simulations $k\,\mathbb Eg_k(0)^2$ rises to about $1.29$ at $k=64$ (standard error $0.06$), and the expected limit is $\lambda\approx1.33$. For the loss, $k^{-1/2}$ is only an upper bound. In the table the excess falls much faster.

So among rules of this kind the lowest constant is that of the oracle. It is approached by letting $k$ grow, and not reached by a fixed rule as far as the simulations show. For samples one lets $k\to\infty$ slowly. A [separate note](string-pilot-samples.md) proves that the oracle's constant is reached this way for piecewise monotone densities in $H^1[0,1]$ without flat stretches, for some sequence $k_n$ that may depend on the density (refereed by an AI agent).
