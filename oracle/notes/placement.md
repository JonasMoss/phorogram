# Where to place a given number of grid points, and a stress test for the pilot

**Status.** Sections 1 to 3: heuristics and small computations, most of which are now theorems, see [the entry](../entries/oracle-loss.md#3-allowed-edges-fixed-before-the-data). Sections 4 and 5: proofs and ideas behind theorems of the entry that are in Lean. In particular $p=\frac12$ and the best placement below are proved in Lean. Code: [sim/placement](../sim/placement/README.txt). $T=n^{1/3}$.

## 1. Placement

The local unit of length is $\ell(x)=(f/(nf'^2))^{1/3}$. Let $\varphi(r)$ be the least cost per unit length in the Gaussian model on a mesh with $r$ cells per unit, so $\varphi(r)=C(1/r)$ in [grid-general.md](grid-general.md), $\varphi(r)\to C$ as $r\to\infty$ and $\varphi(r)\approx r+\frac1{12r^2}$ for small $r$. On a grid with $G\sim\lambda T$ cells and density of knots $\rho$ the risk should satisfy
$$n^{2/3}\,\mathbb E\min_HL\to\int(f|f'|)^{2/3}\,\varphi\Bigl(\lambda\rho\,(f'^2/f)^{-1/3}\Bigr)dx .$$
This is proved in Lean for every $f\in H^1[0,1]$ and every integrable $\rho$ that is bounded below by a positive number (`placed_critical_risk`), also for a $\rho$ estimated from an independent sample (`placed_risk_indep`). For a $\rho$ estimated from the same sample see `sample_menu` and `menu_sample_sharp`. The constant there is written as `gridC`.

*Best placement.* This is a heuristic, but `placed_optimal` (Lean) proves that a $\rho$ bounded below that satisfies the pointwise condition is the best one of its class. Minimize over $\rho\ge0$ with $\int\rho=1$. With $r(x)=\lambda\rho(f'^2/f)^{-1/3}$ the condition is
$$-\varphi'(r(x))\,f(x)=\mu .$$
If $\varphi(r)-C\approx cr^{-p}$, then $r\propto f^{1/(1+p)}$. A knot moved by $w$ near a crossing suggests $p=\frac12$. The values in the table fit $p\approx0.6$. On nested meshes of the same path (`couple.cpp`), which need no value of $C$, the local exponent falls from $0.73$ at $r=2$ to between $0.52$ and $0.60$ for $64\le r\le1024$. So $p=\frac12$ fits the data, and it is now proved (`phi_limit`). With $p=\frac12$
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

*Existence and uniqueness.* Verified in Lean (`best_placement` in `GridGeneral/BestMain.lean`), for every density in $H^1[0,1]$ that is not uniform. The minimum there is one of the limit functional, over all $\rho\ge0$ with integral one. Let $\theta=(f'^2/f)^{1/3}$ and $r=\lambda\rho/\theta$. Since $(f|f'|)^{2/3}=\theta f$, for every price $\mu>0$
$$\int(f|f'|)^{2/3}\varphi(r)\,dx+\mu\lambda\int\rho\,dx=\int\theta\,\bigl(f\varphi(r)+\mu r\bigr)dx$$
on $\{\theta>0\}$, and $\rho=0$ is best where $f'=0$. So the best $r(x)$ depends on $x$ through $f(x)$ only. Let $R(t)$ be a minimizer of $t\varphi(r)+r$ over $r>0$. It exists, since $\varphi$ is continuous, $\varphi(r)\to\infty$ as $r\to0$ and $\varphi\ge C$. Then
$$\rho^*(x)=\frac{\theta(x)}\lambda\,R\bigl(f(x)/\mu\bigr),\qquad\int\theta\,R(f/\mu)\,dx=\lambda .$$

* *No convexity is needed.* $R$ is monotone in $t$ for any choice of minimizers, so the minimizer is unique except for countably many $t$. On a level set $\{f=\mu t\}$ we have $f'=0$ almost everywhere, so $\theta=0$ there. Hence $\rho^*$ is determined almost everywhere by $\mu$, and the budget $B(\mu)=\int\theta R(f/\mu)$ is continuous. The bound $R(t)\le c(t^{1/3}+t)$ and $\theta f^{1/3}=|f'|^{2/3}\in L^1$ give a majorant.
* *Existence.* $B(\mu)\to0$ as $\mu\to\infty$. If $\varphi(r)>C$ for every finite $r$, then $R(t)\to\infty$ as $t\to\infty$, so $B(\mu)\to\infty$ as $\mu\to0$, if $f$ is not uniform. So some $\mu$ has $B(\mu)=\lambda$, and weak duality shows that $\rho^*$ is optimal.
* *Uniqueness.* Another optimal $\rho$ has equality in weak duality with the same $\mu$. So it is a pointwise minimizer almost everywhere, that is $\rho=\rho^*$.
* *What is used about $\varphi$:* continuity, which follows from the scaling bounds, the bounds for small $r$, and $\varphi>C$. The last one is Theorem 1 of [mesh-excess.md](mesh-excess.md), and `sharpC_lt_phi` in Lean.
* *The lower bound on $\rho$.* $\rho^*$ is not bounded below if $f'$ or $f$ gets small. Then it is outside the class of `placed_critical_risk`, and the infimum over that class is not attained. The mixture $(1-\varepsilon)\rho^*+\varepsilon$ is in the class, and its limit tends to the optimum as $\varepsilon\to0$. The majorant is $\max(2,(1-\varepsilon)^{-2})$ times the cost at $\rho^*$, since $\varphi(r')\le2\varphi(r)$ for $r'\ge r$. It is not known that $\varphi$ is monotone.
* *What is not shown.* The minimum is one of the limit functional. The limit theorem for the risk needs $\rho\ge c>0$, so it is not shown that the risk with the placement $\rho^*$ itself tends to this minimum.

*The score form.* Let $\psi=f'/f$ be the score. With $p=\frac12$ the best density of knots is
$$\rho=\frac{f\,|\psi|^{2/3}}J,\qquad J=\int f^{1/3}|f'|^{2/3}=\mathbb E|\psi(X)|^{2/3}.$$
So it is the density itself, tilted by the score. For the Laplace density the score is constant and the best knots are the quantiles, as in the table. For the normal density the weight is $|x|^{2/3}$, with few knots near the mode. $J\le(\mathbb E\psi^2)^{1/3}$, so $J$ is finite if the Fisher information is, also on the line, with no range and no truncation. On $[0,1]$ it is finite for every $f\in H^1$.

*Excess risk.* If $\varphi(r)-C\approx cr^{-1/2}$, the best placement has
$$n^{2/3}\,\mathbb E\min_HL-C\int(f|f'|)^{2/3}\approx c\,J^{3/2}\Bigl(\frac GT\Bigr)^{-1/2},$$
and a uniform grid on an interval of length $\ell$ has $c\,\ell^{1/2}\int f^{1/2}|f'|$ in place of $cJ^{3/2}$. The first is at most the second by Hölder's inequality. For a unimodal $f$ that vanishes at both ends $\int f^{1/2}|f'|=\frac43(\max f)^{3/2}$. A fit to the table of $\varphi$ gives $c\approx0.25$. The relative excess is then about $1.8(G/T)^{-1/2}$ for the normal density, $1.95(G/T)^{-1/2}$ for Laplace and $1.85(G/T)^{-1/2}$ for $t_3$. At $G/T=20$ this is $0.40$, $0.43$, $0.42$, and the table has $0.40$, $0.45$, $0.43$. At $G/T=5$ the formula is too small ($0.80$ against $0.98$ for the normal density).

*Other budgets.* If $\varphi(r)-C$ falls like $r^{-p}$ locally, then $\rho\propto f^{a}|f'|^{2/3}$ with $a=\frac1{1+p}-\frac13$. Small budgets have $p=2$ and $a=0$, the classical density $|f'|^{2/3}$ for approximation by step functions. Large budgets have $a=\frac13$. Only the power of $f$ changes.

*Estimation.* The cross-validated spline satisfies (D), so its slope is consistent, and $\rho$ can be estimated from it. By the score form the knots can be quantiles of the sample, where $X_i$ has weight $|\hat g'(X_i)/\hat g(X_i)|^{2/3}$. Mix $\rho$ with a small share of a uniform grid, so that no gap is too long. If $G/T\to\infty$ the choice of $\rho$ does not matter to first order (`any_knots`).

*A first test* (`rule.py`). Samples from four densities on the line. The knots are the ends of the sample and $G-1$ points placed in between. The histogram is the best one for the true $f$ with these knots, so only the placement is tested. The score is estimated from the same sample, by a Gaussian kernel estimate with the normal reference bandwidth for the derivative, and $\rho$ has a share $0.1$ of equal weights. Mean risk divided by $C\int(f|f'|)^{2/3}n^{-2/3}$, $n=10^4$, 60 samples, standard errors about $0.05$, the same samples in each row.

| density | $G/T$ | uniform on the range | quantiles | estimated score | true score |
|---|---|---|---|---|---|
| normal | 5 | 2.16 | 2.49 | 1.84 | 1.83 |
| normal | 20 | 1.35 | 1.30 | 1.21 | 1.20 |
| Laplace | 5 | 3.80 | 2.11 | 2.07 | 2.10 |
| Laplace | 20 | 1.91 | 1.35 | 1.35 | 1.34 |
| $t_3$ | 5 | 14.4 | 2.15 | 2.04 | 2.06 |
| $t_3$ | 20 | 2.90 | 1.30 | 1.28 | 1.27 |
| mixture | 5 | 2.78 | 3.14 | 2.31 | 2.27 |
| mixture | 20 | 1.68 | 1.63 | 1.50 | 1.48 |

The mixture is $0.6\,N(-1.5,1)+0.4\,N(1.5,0.4^2)$. The estimated score does about as well as the true one. The gain over quantiles is large for a small budget and small for a large one, and there is none for Laplace, as the formula says.

## 2. Stress test

*The boundary of the class.* Let $f_\alpha$ have a cusp $|x-x_0|^\alpha$ and be smooth elsewhere. It is in $H^1$ if and only if $\alpha>\frac12$. $\int(f|f'|)^{2/3}$ is finite for every $\alpha>0$, so the oracle should keep the rate $n^{-2/3}$. The best linear spline on a uniform mesh has risk of order $n^{-(2\alpha+1)/(2\alpha+2)}$ for $\alpha\neq\frac12$ below saturation, so relative to the oracle
$$n^{(1-2\alpha)/(6(\alpha+1))}.$$
This tends to zero exactly when $\alpha>\frac12$. The pilot fails there, not the oracle. In $H^s$, $1<s\le2$, the ratio is of order $n^{-2(s-1)/(3(2s+1))}$ at most. Linear splines gain nothing beyond $s=2$.

The next table does not compare histograms. It is the risk of the *pilot*, the best dyadic spline (the mesh is chosen with knowledge of $f$), divided by the limiting risk of the oracle *histogram*, $C\int(f|f'|)^{2/3}n^{-2/3}$. A spline is not a histogram, so values below one are possible. The sharp theorem needs this ratio to tend to zero. The cusp is at $0.4$ on $[0,1]$. For the jump the integral is zero and the entry is the risk times $n^{2/3}$.

| density | $n=10^3$ | $10^4$ | $10^6$ | $10^8$ | $10^{10}$ | exponent |
|---|---|---|---|---|---|---|
| normal shape | 1.67 | 1.15 | 0.61 | 0.28 | 0.15 | $-0.133$ |
| $\alpha=1$ (Laplace) | 2.22 | 1.55 | 1.17 | 0.75 | 0.50 | $-0.083$ |
| $\alpha=0.75$ | 2.58 | 1.68 | 1.28 | 1.04 | 0.86 | $-0.048$ |
| $\alpha=0.5$ | 2.77 | 2.27 | 2.40 | 2.55 | 2.68 | $0$ |
| $\alpha=0.25$ | 2.99 | 3.56 | 4.36 | 5.22 | 8.51 | $0.067$ |
| jump | 2.33 | 3.61 | 6.48 | 14.10 | 35.73 | $0.167$ |

*The fitted histogram against the oracle.* This ratio is at least one in every sample. Both are computed on the same samples, over all partitions with ends at the observations or midway between them (`fitted.cpp`). Entries are ratios of mean risks to the oracle's mean risk at the same $n$, and the standard errors of the second number are between $0.04$ and $0.17$.

| density | $n=300$: pilot, fit | $n=1000$: pilot, fit | $n=3000$: pilot, fit |
|---|---|---|---|
| normal shape | 1.60, 1.79 | 1.54, 1.83 | 1.21, 1.54 |
| $\alpha=1$ | 2.20, 2.42 | 2.33, 2.49 | 2.34, 2.67 |
| $\alpha=0.5$ | 3.17, 3.21 | 3.00, 3.08 | 2.58, 2.72 |
| $\alpha=0.25$ | 3.68, 3.69 | 3.55, 3.58 | 3.32, 3.41 |

The oracle's mean risk is $0.66$ to $0.83$ times its limiting value here. With only 12 samples at $n=3000$ these are rough numbers. At these $n$ the fitted histogram is slightly worse than its own pilot, and far from the limit one.

*Inside the class.* The limit theorems hold for each fixed $f\in H^1$, not uniformly over balls. Add bumps of random sign with width $w=bn^{-1/3}$ and height $h$, $nh^2w/f=\tau$. Then $\int f_n'^2$ stays bounded, the signs cannot be learned, and the error of every estimate is of order $n^{-2/3}$, like the oracle's risk. The ratio is a function of $\tau$ and $b$ in a local model. *Open:* its supremum, and the excess risk of the fitted histogram.

## 3. Questions

1. The full rule in simulations: one pilot gives the weights of the knots and is the target of the fit. Compare with uniform grids and quantiles at the same $G$, and with the oracle at the same $n$. So far [rule.py](../sim/placement/README.txt) and section 7 of [score-knots.md](score-knots.md) fit the histogram to the true $f$.
2. The excess of the fitted histogram, in place of the error of the pilot, in both stress tests.
3. Pilots that adapt to a jump, such as splines with free knots.

## 4. Proofs for a general curve

The notation is that of [the entry](../entries/oracle-loss.md#where-the-edges-go): $\theta=(f'^2/f)^{1/3}$, a budget $\nu$, $r=\nu\rho/\theta$, $I_p=\int\theta f^{1/(1+p)}$ and $\rho_p=\theta f^{1/(1+p)}/I_p$. The statements are there and in Lean. No human has read this.

**The lemma on the best places** ([`best_edges`](../lean/EdgePlaces/Power.lean)). Hölder's inequality with the exponents $1+p$ and $(1+p)/p$ gives
$$I_p=\int(\theta f\,r^{-p})^{\frac1{1+p}}\,(\theta r)^{\frac p{1+p}}\le\Bigl(\int\theta f\,r^{-p}\Bigr)^{\frac1{1+p}}\nu^{\frac p{1+p}},$$
since $\int\theta r\le\nu$. There is equality only when $r\propto f^{1/(1+p)}$. $\square$

**Theorem C, large budgets** ([`ends_limit`](../lean/EdgePlaces/Ends.lean)). A second AI agent checked this proof. $\psi$ is the curve, $C$ its end, and $c$ and $p$ are the constant and the power with which it gets there.

*Lower bound.* Let $0\le\kappa<c$ and $0<N<I_p$, put $k=\nu/N$, and charge $\kappa p\,k^{-1-p}$ for each edge. By calculus $f\,r^{-p}+p\,k^{-1-p}\,r\ge(1+p)\,k^{-p}f^{1/(1+p)}$ for all $r>0$, with equality at $r=k f^{1/(1+p)}$. Let $R$ be such that the excess of $\psi$ is at least $\kappa r^{-p}$ for $r>R$ and at least $m>0$ for $r\le R$. Then
$$\theta f\,(\psi(r)-C)+\kappa p\,k^{-1-p}\,\theta r\ge\kappa(1+p)\,k^{-p}\,\theta f^{1/(1+p)}\quad\text{where}\quad mf^{p/(1+p)}\ge\kappa(1+p)k^{-p},$$
and elsewhere the left side is at least zero. For large $\nu$ the set on the right has more than $N$ of $I_p$. Integrate and use $\int\theta r\le\nu$: the excess is at least $\kappa N^{1+p}\nu^{-p}$. Let $\kappa\to c$ and $N\to I_p$. This holds for all $\rho$ at once.

*Upper bound.* If $p\ge2$ take $\rho=\rho_p$, so $r=\frac\nu{I_p}f^{1/(1+p)}$. Where $r\ge R$ the excess is at most $\kappa r^{-p}$ with $\kappa>c$ near $c$, and this is the lemma. Where $r<R$ it is at most $Br^{-p}$, and the share of $I_p$ from there tends to zero. If $p<2$ take $\rho=(1-\delta)\rho_p+\delta$ with $\delta=\nu^{-(2-p)/4}$. Where $r<R$ the extra excess is at most $Br^{-2}$. There $r\ge\delta\nu/\theta$ and $\theta^3f=f'^2$, so it adds at most $B(\delta\nu)^{-2}\int f'^2=O(\nu^{-p-(2-p)/2})$. If $f$ is uniform, both sides are zero. $\square$

**Equal $r$ is never best for allowed edges** ([`equal_not_best`](../lean/EdgePlaces/Short.lean)). The idea: the best $r$ minimizes $f\varphi(r)+\mu r$ at almost every $x$ with $f'\ne0$, for some $\mu>0$. If one $r$ did so for two values of $f$, then $\varphi$ would have a corner there where the slope jumps up. It has none ([`best_once`](../lean/EdgePlaces/Short.lean)), because the least cost per cell is a concave function of the cube of the cell width.

## 5. Other weights in the loss

Ideas of the proofs of [the theorem in the entry](../entries/oracle-loss.md#other-weights-in-the-loss) on the loss $\int v\,(H-f)^2$. The proofs are in [LossWeight](../lean/LossWeight/Main.lean). No human has read this.

*Bins chosen after the data.* On a short block $v$ is nearly a constant $w$. There $w$ times the loss plus $t$ for each bin is $w$ times the squared error with the price $t/w$. So the proof for $v=1$ works on each block, and the blocks add up. The limit with a price may have corners in $t$ when $vf$ is constant on a set, as for $v=1/f$. Then $v$ is replaced by $v(1+ax)$ with a small $a$, for which there are none.

*Bins fixed before the data.* The bins are short, so on each one $v$ is within a factor $1+\delta$ of its value at the left end. That leaves the bias and the noise of each bin, with these values as weights. For $1/f$ the noise is $\nu$ wherever the bins are, so only the bias depends on $\rho$, and $\theta^3\rho^{-2}\ge3\Theta^2\theta-2\Theta^3\rho$. For $v=1$ the noise does depend on $\rho$, and $\theta/\Theta$ is best only at the best number $\nu=6^{-1/3}\Theta$ (**Paper**, by Lagrange multipliers, not refereed).
