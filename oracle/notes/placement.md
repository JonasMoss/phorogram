# Where to place a given number of grid points, and a stress test for the pilot

**Status.** Heuristics and small computations. Nothing here is proved unless it says so. Code: [sim/placement](../sim/placement/README.txt). $T=n^{1/3}$.

## 1. Placement

The local unit of length is $\ell(x)=(f/(nf'^2))^{1/3}$. Let $\varphi(r)$ be the least cost per unit length in the Gaussian model on a mesh with $r$ cells per unit, so $\varphi(r)=C(1/r)$ in [grid-general.md](grid-general.md), $\varphi(r)\to C$ as $r\to\infty$ and $\varphi(r)\approx r+\frac1{12r^2}$ for small $r$. On a grid with $G\sim\lambda T$ cells and density of knots $\rho$ the risk should satisfy
$$n^{2/3}\,\mathbb E\min_HL\to\int(f|f'|)^{2/3}\,\varphi\Bigl(\lambda\rho\,(f'^2/f)^{-1/3}\Bigr)dx .$$
For uniform $\rho$ on $[0,1]$ this is `grid_critical_risk`, proved in Lean. The general case is not proved.

*Best placement.* Minimize over $\rho\ge0$ with $\int\rho=1$. With $r(x)=\lambda\rho(f'^2/f)^{-1/3}$ the condition is
$$-\varphi'(r(x))\,f(x)=\mu .$$
If $\varphi(r)-C\approx cr^{-p}$, then $r\propto f^{1/(1+p)}$. A knot moved by $w$ near a crossing suggests $p=\frac12$. The simulated values fit $p\approx0.6$. With $p=\frac12$
$$\rho\propto f^{1/3}|f'|^{2/3}.$$

| $r$ | 0.55 | 1 | 2 | 4 | 8 | 16 | 32 | 96 |
|---|---|---|---|---|---|---|---|---|
| $\varphi(r)$ | 0.760 | 0.564 | 0.433 | 0.357 | 0.308 | 0.283 | 0.258 | 0.248 |

Limiting risk divided by the oracle's $C\int(f|f'|)^{2/3}$, $C=0.219$. Uniform grids cover $\pm4.5$ (normal), $\pm10$ (Laplace), $\pm25$ ($t_3$).

| density | $G/T$ | uniform | equal probability | $\rho\propto f^{1/3}\lvert f'\rvert^{2/3}$ | best |
|---|---|---|---|---|---|
| normal | 5 | 2.54 | 3.79 | 2.13 | 1.98 |
| normal | 20 | 1.60 | 1.56 | 1.41 | 1.40 |
| Laplace | 5 | 4.15 | 2.38 | 2.38 | 2.11 |
| Laplace | 20 | 2.15 | 1.46 | 1.46 | 1.45 |
| $t_3$ | 5 | 10.45 | 2.32 | 2.43 | 2.06 |
| $t_3$ | 20 | 2.82 | 1.47 | 1.45 | 1.43 |

*Estimation.* The cross-validated spline satisfies (D), so its slope is consistent, and $\rho$ can be estimated from it. Mix $\rho$ with a small share of a uniform grid, so that no gap is too long. If $G/T\to\infty$ the choice of $\rho$ does not matter to first order (`any_knots`).

## 2. Stress test

*The boundary of the class.* Let $f_\alpha$ have a cusp $|x-x_0|^\alpha$ and be smooth elsewhere. It is in $H^1$ if and only if $\alpha>\frac12$. $\int(f|f'|)^{2/3}$ is finite for every $\alpha>0$, so the oracle should keep the rate $n^{-2/3}$. The best linear spline on a uniform mesh has risk of order $n^{-(2\alpha+1)/(2\alpha+2)}$ for $\alpha\neq\frac12$ below saturation, so relative to the oracle
$$n^{(1-2\alpha)/(6(\alpha+1))}.$$
This tends to zero exactly when $\alpha>\frac12$. The pilot fails there, not the oracle. In $H^s$, $1<s\le2$, the ratio is of order $n^{-2(s-1)/(3(2s+1))}$ at most. Linear splines gain nothing beyond $s=2$.

Risk of the best dyadic spline (the mesh is chosen with knowledge of $f$) divided by $C\int(f|f'|)^{2/3}n^{-2/3}$. The cusp is at $0.4$ on $[0,1]$. For the jump the integral is zero and the entry is the risk times $n^{2/3}$.

| density | $n=10^3$ | $10^4$ | $10^6$ | $10^8$ | $10^{10}$ | exponent |
|---|---|---|---|---|---|---|
| normal shape | 1.67 | 1.15 | 0.61 | 0.28 | 0.15 | $-0.133$ |
| $\alpha=1$ (Laplace) | 2.22 | 1.55 | 1.17 | 0.75 | 0.50 | $-0.083$ |
| $\alpha=0.75$ | 2.58 | 1.68 | 1.28 | 1.04 | 0.86 | $-0.048$ |
| $\alpha=0.5$ | 2.77 | 2.27 | 2.40 | 2.55 | 2.68 | $0$ |
| $\alpha=0.25$ | 2.99 | 3.56 | 4.36 | 5.22 | 8.51 | $0.067$ |
| jump | 2.33 | 3.61 | 6.48 | 14.10 | 35.73 | $0.167$ |

*Inside the class.* The limit theorems hold for each fixed $f\in H^1$, not uniformly over balls. Add bumps of random sign with width $w=bn^{-1/3}$ and height $h$, $nh^2w/f=\tau$. Then $\int f_n'^2$ stays bounded, the signs cannot be learned, and the error of every estimate is of order $n^{-2/3}$, like the oracle's risk. The ratio is a function of $\tau$ and $b$ in a local model. *Open:* its supremum, and the excess risk of the fitted histogram.

## 3. Questions

1. The limit for nonuniform grids (the proof of `grid_critical_risk` should carry over).
2. The order of $\varphi(r)-C$.
3. The same with an estimated $\rho$, in simulations with real samples.
4. The excess of the fitted histogram, in place of the error of the pilot, in both stress tests.
5. Pilots that adapt to a jump, such as splines with free knots.
