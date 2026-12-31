# The taut string histogram, and a factor 3

*By an AI agent. The limit in section 2 has a [proof](taut-string-limit.md) for densities on $[0,1]$, verified in [Lean](../lean/TautString.lean). Simulations in [sim/tautstring](../sim/tautstring).*

## 1. What it is

[Davies and Kovac (2004)](https://arxiv.org/pdf/math/0410071). $F_n$ is the empirical distribution function. Take the tube $|S-F_n|\le\varepsilon$ and pull a string tight through it, from the start of $F_n$ to its end. The string $S$ is piecewise linear, and its slope is a step function. It has the fewest modes among all functions in the tube.

* **Between modes** the string touches one side of the tube only. Where $f$ decreases it is the least concave majorant of $F_n-\varepsilon$, and where $f$ increases the greatest convex minorant of $F_n+\varepsilon$. The shift does not change slopes. So there it is locally the Grenander estimator, and the height of a bin is $N_I/(n|I|)$.
* **At a local extreme** the string crosses the tube. At a peak its slope is $(N_I-2\varepsilon n)/(n|I|)$, too low. The program `pmden` replaces it by $N_I/(n|I|)$ (`extrema.mean=TRUE`, the default). With that it is a histogram in the usual sense.

Details of `pmden`: edges are at observations, and a bin counts gaps, so $n$ is replaced by $n-1$. The radius is half the first bound that is exceeded in tests of uniformity based on generalized Kuiper metrics, repeated until none is, followed by local squeezing. After squeezing, the height of some bins is the slope of the string and not the share of the sample ([details](taut-string-tube.md#4-what-pmden-does)). There is no pilot and no bandwidth.

![The taut string and its histogram](taut-string.png)

*A simulated sample with $n=200$ and $\varepsilon=0.06$. Code: [picture.R](../sim/tautstring/picture.R).*

### Definition

Let $X_{(1)}<\dots<X_{(n)}$, and let $F_n$ be linear between $F_n(X_{(i)})=(i-1)/(n-1)$. The string is
$$
S=\arg\min\Big\{\int\sqrt{1+S'(x)^2}\,dx:\ |S-F_n|\le\varepsilon,\ S=F_n\text{ at }X_{(1)}\text{ and }X_{(n)}\Big\}.
$$
Every strictly convex function of $S'$ gives the same minimizer. With the square, duality gives the slope $s=S'$ directly:
$$
s=\arg\min_{g}\Big\{\tfrac12\int g^2-\int g\,dF_n+\varepsilon\operatorname{TV}(g)\Big\}.
$$
The first two terms are the usual least squares criterion for a density. So the string is least squares with a penalty on total variation, and $\varepsilon$ is the penalty.

**Heights.** Let $I$ be a bin, $P_I$ the increase of $F_n$ over it, and give each end the sign $+1$ on the upper wall, $-1$ on the lower wall, $0$ at the ends of the sample. Then
$$
s_I=\frac{P_I+\varepsilon(\sigma_{\rm right}-\sigma_{\rm left})}{|I|}.
$$
The correction is $0$ on monotone stretches, $-2\varepsilon$ at a peak and $+2\varepsilon$ at a dip. The histogram uses $h_I=P_I/|I|$ everywhere.

### Algorithm

```
start at the first observation, on F_n
repeat
    L = -infinity, U = infinity              # slopes that still fit through the tube
    for each observation t to the right:
        a = slope from the current knot to the lower wall at t
        b = slope from the current knot to the upper wall at t
        if a > U:  new knot where U was set, on the upper wall; restart from it   # bends up
        if b < L:  new knot where L was set, on the lower wall; restart from it   # bends down
        L = max(L, a),  U = min(U, b)
until the last observation is reached
heights = (share of the data in the bin) / (length of the bin)
```

[string.R](../sim/tautstring/string.R) has this in base R. It agrees with `pmden` to rounding error on 400 random samples of four densities, with a tube of fixed width. Restarting makes it quadratic at worst. The version of Davies and Kovac is linear.

## 2. The loss: the oracle's functional with a constant three times as large

For a decreasing density on $[0,1]$, bounded away from zero, with two continuous derivatives and $f'\ne0$, Kulikov and Lopuhaä ([Theorem 1.1](https://arxiv.org/pdf/math/0602244), $k=2$) give for the Grenander estimator
$$
n^{2/3}\int(\hat f_n-f)^2\to G\int(f|f'|)^{2/3}\ \text{in probability},\qquad G=4^{2/3}\operatorname{Var}Z\approx0.664,
$$
where $Z=\arg\max_t(W(t)-t^2)$ and $\operatorname{Var}Z\approx0.2636$ is the variance of Chernoff's distribution. [The entry](../entries/taut-string.md#2-the-size-of-the-constant) says where the number comes from and has bounds for $G$ in Lean. The oracle has $C\approx0.22$ in place of $G$, so the ratio is about $3.0$.

**The taut string has the same limit.** [Theorem](taut-string-limit.md): let $f\in H^1[0,1]$ be piecewise monotone, $n^{2/3}\varepsilon_n\to\infty$ and $\varepsilon_n=O(n^{-1/2})$. Then the histogram has $n^{2/3}\,\mathbb E\int(h-f)^2\to G\int(f|f'|)^{2/3}$. The theorem is about the string on $[0,1]$, tied at $0$ and $1$, with a tube of fixed width. On the line, and tied at the first and last observation, the limit is the same (**Lean**, [`string_line`](../lean/StringLine/Risk.lean), [proof](taut-string-line.md)). The version above, with $F_n$ linear between observations, and the choice of the tube by `pmden` are covered on $[0,1]$ only, in probability ([proof](taut-string-tube.md)). For the string of the theorem a radius chosen from the sample is covered in [Lean](../entries/taut-string.md#5-at-real-sample-sizes).

For comparison, the best regular histogram has $(3/4)^{2/3}(\int f'^2)^{1/3}$. By Hölder $\int(f|f'|)^{2/3}\le(\int f'^2)^{1/3}$, and $G<(3/4)^{2/3}$ ([Lean](../entries/taut-string.md#2-the-size-of-the-constant)), so asymptotically the taut string beats every regular histogram, for every such $f$.

**It cannot be sharp.** The Grenander estimator has of order $n^{1/3}$ bins, and by the [threshold theorem](threshold.md) so few bins always lose a fixed percentage.

## 3. Simulations

**The constant.** $n^{2/3}\,\mathbb EL/\int(f|f'|)^{2/3}$ with $\varepsilon=n^{-1/2}$ and corrected heights at the modes. The limit in section 2 is $0.664$. 400, 200 and 60 samples.

| Density | Tube | $n=10^3$ | $n=10^4$ | $n=10^5$ |
|---|---|---|---|---|
| normal | $n^{-1/2}$ | 0.83 | 0.77 | 0.70 |
| | automatic | 1.05 | 0.94 | 0.82 |
| logistic | $n^{-1/2}$ | 0.80 | 0.72 | 0.72 |
| | automatic | 0.95 | 0.84 | 0.79 |
| Laplace | $n^{-1/2}$ | 0.87 | 0.83 | 0.81 |
| | automatic | 0.98 | 0.93 | 0.88 |
| skewed bimodal | $n^{-1/2}$ | 1.11 | 1.07 | 0.86 |
| | automatic | 1.40 | 0.88 | 0.79 |

Standard errors are at most $0.02$. All values are above $0.664$ and most still fall at $n=10^5$, as they should by the [theorem on the line](taut-string-line.md), if joining the observations by lines makes no difference. Slow convergence is expected. The share of the bin at a smooth mode is of order $n^{-1/6}$. The Laplace density has a cusp, where the bin has length of order $\varepsilon^{1/2}$ and a share of order $n^{-1/12}$. For the skewed bimodal density the tube $n^{-1/2}$ is too wide to show the second mode in most samples with $n\le10^4$. The automatic tube is that of `pmden`.

**Against the other methods.** The ten densities and the samples of [sim/bd](../sim/bd), 1000 samples for each density and $n$ (100 for $n=4096$). Median over the densities of the mean loss divided by that of the oracle on a fixed grid.

| $n$ | 20 | 50 | 100 | 250 | 1000 | 4096 |
|---|---|---|---|---|---|---|
| Kernel, cross-validated | 2.57 | 2.41 | 2.13 | 2.06 | 1.65 | 1.41 |
| **Taut string** | 7.10 | 4.65 | 3.44 | 4.06 | 3.49 | 3.08 |
| Freedman–Diaconis | 2.96 | 2.97 | 2.90 | 3.79 | 3.84 | 3.63 |
| Birgé–Rozenholc | 2.68 | 3.47 | 3.48 | 4.92 | 4.81 | 4.44 |
| Regular and irregular (RMG) | 30.47 | 19.24 | 6.96 | 5.15 | 3.75 | 4.03 |

* The factor for the taut string is close to $3$ for large $n$. The fit to a kernel estimate with cross-validated width has a smaller mean loss for at least eight of the ten densities at every $n$, and for nine from $n=250$ on.
* The exception is the density with tails $|x|^{-3/2}$. There the taut string beats even the oracle on the grid, whose bins far out are fixed. This is a weakness of the grid in our program.
* The taut string is stable: its ratio is never above $6.0$ for $n\ge1000$.
* For small $n$ it is poor.

## 4. Questions

1. Prove the limit for the risk of `pmden`. In probability on $[0,1]$ see [taut-string-tube.md](taut-string-tube.md). For a given tube see [taut-string-limit.md](taut-string-limit.md) and, on the line, [taut-string-line.md](taut-string-line.md).
2. A penalty with the oracle's constant is in [penalized-sharp.md](penalized-sharp.md). Its parameters can be chosen from the sample. Is $G$ the best constant for a method without a pilot? We found no such class at a fixed $f$, but a uniform bound near $f$, see [string-optimality.md](string-optimality.md). For histograms with $O(n^{1/3})$ bins computed from the sample it is not, see [Theorem 5 of the entry](../entries/taut-string.md#3-compared-with-other-histograms).
3. Can the string serve as a pilot? Its own risk is of order $n^{-2/3}$, and the theorem on pilots asks for $o(n^{-2/3})$. So it would have to be smoothed first. Simulations are in [string-pilot.md](string-pilot.md): it then does about as well as a kernel estimate, not better.
