# One local model for the oracle bin count

Track E of the [count plan](count-plan.md). Notation as in [count-law.md](count-law.md). Code and data: [sim/localmodel](../sim/localmodel/README.txt).

## 1. Results

| Question | Answer | Status |
|---|---|---|
| $\kappa=\lim M(N)/\sqrt N$ | $0.52$, statistical error $0.01$, extrapolation $\pm0.04$ | Simulation |
| $v=\lim V(N)/N$ | $0.375\pm0.015$ | Simulation |
| Is the mean universal? | At $n=10^4$ one function predicts six densities within 1.7% (all within 1.5 SE). **For smaller $n$ the Cauchy fails by 3 to 5%** | Simulation |
| Is the variance universal? | Yes. Observed over predicted is 1.001 (0.009) for certified fits with $n\ge300$ | Simulation |
| Share of bins with one observation | Below $1/e$, minimum 0.337 near $N=100$, 0.348 at $N=1000$. Consistent with the limit $1/e$ | Simulation |
| $\kappa$ from the density at zero ([mean-constant.md](mean-constant.md)) | The finite-$N$ identity holds. No independent value, see section 6 | Simulation |
| Old solver [countlaw.cpp](../sim/countlaw/countlaw.cpp) | About 0.4% too few bins. Variances and shares are fine | Certified comparison |

**Predictions that failed**

1. $\kappa\approx0.6$ in count-law.md is too high. $M(N)/\sqrt N$ is already 0.60 at $N=1000$ and still falls.
2. The correction is not $N^{-1/2}$, that is $n^{-1/3}$ in the sample size. That form is rejected ($\chi^2=73$ on 2 df for $N\ge30$).
3. The Cauchy mean is 4.7% below the prediction at $n=300$ and 3.5% below at 3000.
4. The excess at a point with $f'=0$ should grow like $n^{2/5}$ (section 2). For Beta(2,2) it stays near one bin from $n=30$ to 1000.

![Local model](../sim/localmodel/local-model.png)

Bars are two standard errors. Top right: fits of the old solver.

## 2. The local model

$f$ linear near $x$ with slope $\pm g$, $\ell=(f/(ng^2))^{1/3}$, $N=nf\ell=n^{2/3}f^{4/3}g^{-2/3}$. In units of $\ell$, a bin of length $h$
with $k$ observations has loss

$$
\frac{n}{f}\int(H-f)^2=\frac{h^3}{12}+\frac{(k-\Lambda)^2}{Nh},\qquad \Lambda=n\int f. \tag{1}
$$

This is exact for linear $f$, because the bias and the noise term are orthogonal.
**The local model** keeps (1) and replaces the sample by a Poisson process of constant rate $N$, so $\Lambda=Nh$. On a window $[0,T]$ let

$$
M(N)=\lim\frac{\mathbb E\,m}{T},\quad V(N)=\lim\frac{\operatorname{Var}m}{T},\quad C(N)=\lim\frac{\operatorname{Cov}(m,\#\text{points})}T,\quad
\kappa=\lim\frac{M(N)}{\sqrt N},\quad v=\lim\frac{V(N)}N .
$$

**What is dropped.** The rate changes by the relative amount $g\ell/f=N^{-1/2}$ per unit, exactly. Reflection reverses its sign and leaves
$M$ and $V$ unchanged, so its first-order effect cancels, and the local error should be $O(1/N)$ relative (heuristic). Curvature behaves the same way.
Three places need more:

* an end with $f>0$ adds a constant number of bins, $e(N)$, measured on the windows,
* near a point with $f'=0$ the problem is quadratic. Its scale is $N_0=n^{4/5}f^{6/5}|f''|^{-2/5}$ observations, and it should add $q\sqrt{N_0}$ bins, relative order $n^{-4/15}$,
* where $N\lesssim1$ (tails, zeros of $f$) the density is not linear on the scale of a bin.

**Prediction**, with $X\sim f$ and $N(x)$ as above:

$$
\mathbb E\,m\approx n\,\mathbb E\frac{M(N(X))}{N(X)}+\sum_{\text{ends}}e(N),\qquad
\operatorname{Var}m\approx n\,\mathbb E\frac{V(N(X))}{N(X)}-n\Bigl(\mathbb E\frac{C(N(X))}{N(X)}\Bigr)^2. \tag{2}
$$

The last term accounts for the fixed sample size. For $N\to\infty$, (2) gives $\kappa I(f)n^{2/3}$ and $vn$.

## 3. The solver

Up to terms that telescope over the partition, the cost of a bin $(s,t)$ with $k$ observations is $k^2/(Nh)+h^3/12$, which is
jointly convex in $(s,t)$. So for a **fixed list of ranks** (observations left of each knot) the best knots solve a strictly convex problem. Only the list is combinatorial.

**Certificate.** The gaps between observations are cut into cells, plus one cell of width zero at each side of every observation (knots there
may use either count). For two cells, the minimum of the bin cost over both is found in closed form, after a linear price on each knot has been added
and subtracted. A shortest path over cells is then a lower bound, any partition an upper bound. Cells and bins above the upper bound are deleted, the rest is split, until
every surviving partition has the **same number of occupied bins**. That number is certified up to floating-point rounding. Two more rules delete bins:

1. *First contact.* Inside a bin, the fitted and the empirical CDF do not meet strictly between two observations. A split at distance $a,b$ from the ends with height difference $z$ changes the loss by
   $-(2z\Delta-z^2w/(ab))$, where $\Delta\ne0$ is the difference of the mean densities on both sides. At a meeting $z=0$, so a small shift of the right sign gains.
2. *Stationarity.* At a knot strictly between observations the derivative of the total cost is zero, so both neighbouring bins have the same marginal cost.

**Checks.** All rank lists were enumerated on small samples, each solved as a convex problem.

| Model | Samples | Wrong counts |
|---|---:|---:|
| Linear density, $n=6$, 8, 10 | 3500 | 0 |
| Beta(2,2), $n=5$, 8, 10, empty bins only at the right end | 860 | 0 (one unsolved) |
| Local, $N=10$, 30, 100, up to 12 points | 4730 | 0 |
| Local, $N=0.3$, 1, 3, up to 7 points, empty bins allowed | 783 | 0 |

**An error found this way.** An earlier version started from a wrong bound: it took zero as lower bound for the remaining cost *after* prices, which can be negative.
It gave wrong "certified" counts in up to 5% of tiny samples. For the linear density it failed visibly in 13 of 40,000 fits with $n\le100$. Comparing pruning rules with each other had not shown it, because all variants shared the bound.
All results below use the corrected solver, except windows 1 to 860 at $N=1000$. Repeated with the corrected solver, 158 of these and all windows for $N\le30$ gave the same certified counts
(one exception in 280,000, at $N=0.3$, was a memory limit).

**Hard windows.** At $N=1000$ about 2% of the windows exceed the memory limit. They have far more bins than average (up to 562 against about 320), so leaving them out
biases $M(1000)$ downwards. They were solved separately. One window in 1500 is left out: two partitions with 1e-10 difference in loss have counts that differ by one.

**Limits of the certificate.** It covers the number of bins. The list of ranks can still differ in a few bins, which affects the bin contents. This changed positions in less than 0.6% of the windows.
Empty bins are allowed for $N<10$ only. None occurred in tests at $N=10$ to 30.

## 4. Constants

Windows of length 16 (40,000 for $N\le30$, then 8000, 6000 and 1499) and 48 ($N\le100$). Middle part, at least 3 units from the ends. For $N\le100$ the table uses the long windows.

| $N$ | $M/\sqrt N$ (SE) | $V/N$ (SE) | Ends: $e/\sqrt N$ (SE) | Share of one (SE) |
|---:|---:|---:|---:|---:|
| 1 | 0.8073 (0.0007) | 0.438 (0.003) | -0.050 (0.005) | 0.8108 (0.0008) |
| 3 | 0.9044 (0.0006) | 0.301 (0.002) | 0.044 (0.005) | 0.5563 (0.0007) |
| 10 | 0.8437 (0.0008) | 0.341 (0.003) | 0.144 (0.007) | 0.3927 (0.0005) |
| 30 | 0.7637 (0.0011) | 0.371 (0.005) | 0.201 (0.009) | 0.3463 (0.0004) |
| 100 | 0.6949 (0.0024) | 0.381 (0.010) | 0.243 (0.021) | 0.3368 (0.0007) |
| 300 | 0.6395 (0.0025) | 0.367 (0.008) | 0.271 (0.012) | 0.3411 (0.0006) |
| 1000 | 0.6030 (0.0049) | 0.357 (0.016) | 0.298 (0.025) | 0.3477 (0.0009) |

As $N\to0$ every bin holds one observation and $M/N\to1$.

**Mean.** Windows at different $N$ share one Brownian path, which makes the changes more precise than the values: from $N=30$ on they are $-0.071$ (0.003), $-0.047$ (0.0015) and
$-0.039$ (0.0024) per step. Fits to values and changes:

| Form, $N\ge10$ | $\kappa$ | $\chi^2$ (df) | $N\ge30$: $\kappa$ | $\chi^2$ (df) |
|---|---:|---:|---:|---:|
| $N^{-1/2}$ | 0.646 | 458 (3) | 0.588 | 73 (2) |
| $N^{-1/3}$ | 0.575 | 101 (3) | 0.538 | 6.1 (2) |
| $N^{-1/4}$ | 0.505 | 10.6 (3) | 0.491 | 1.1 (2) |
| $N^{-1/2},N^{-1}$ | 0.570 | 15.7 (2) | 0.562 | 4.8 (1) |
| $N^{-1/3},N^{-2/3}$ | 0.522 | 1.0 (2) | 0.525 | 0.6 (1) |
| $N^{-1/2}\log N,N^{-1/2}$ | 0.542 | 1.3 (2) | 0.541 | 1.2 (1) |
| $N^{-1/4},N^{-1/2}$ | 0.486 | 3.9 (2) | 0.500 | 0.1 (1) |
| free power | 0.474 | 4.8 (2) | 0.508 | 0.2 (1) |

The forms that fit give 0.47 to 0.56. The free exponent is 0.22 to 0.28, but it is not a stable estimate of a true exponent. Theory for the correction is missing, and it would narrow $\kappa$ more than further
simulation: at $N=3000$ the fitted forms differ by less than 0.01.

**Variance.** $V$ is the sum of all covariances. Half-unit cells have correlation 0.10 to 0.16 at distance $1/2$, slightly negative values from 1 to 2.5, and a small positive tail up to about distance 6.
Stopping the sum at distance 3 gives values 4 to 6% too low for $N=10$ to 100. The table sums to distance 10 (5 for the last two rows, which may therefore be a few percent low). There is no trend
beyond $N=30$. So $v\approx0.375$, below $2-\pi/2=0.429$ of flat densities, which answers the question in [variance-clt.md](variance-clt.md).

**Covariance with the sample size.** Scaling gives $C\to M/3$ (rate $1+\delta$ changes $M$ by $(1+\delta)^{1/3}$). Measured $C/M$: 0.244 (0.011) at $N=10$, 0.252 (0.022) at 30, 0.40 (0.10) at 100.
So it is smaller at moderate $N$. The effect on $\operatorname{Var}m$ is below 1% for $n\ge1000$.

## 5. One model against six densities

Formula (2), no parameter fitted to these data. Ratios observed over predicted, SE in units of the last digit.

| $n$ | Linear, certified | Beta(2,2), certified | Exponential | Normal | Logistic | Cauchy |
|---:|---:|---:|---:|---:|---:|---:|
| 30 | 1.037 (2) | 1.071 (2) | | | | |
| 100 | 1.010 (2) | 1.053 (2) | 0.982 (7) | 1.028 (7) | 1.014 (7) | **0.960** (5) |
| 300 | 0.992 (3) | 1.027 (3) | **0.963** (8) | 1.020 (8) | 0.984 (8) | **0.953** (5) |
| 1,000 | 0.991 (4) | 1.010 (6) | 0.976 (7) | 1.010 (7) | 0.989 (6) | **0.968** (5) |
| 3,000 | 1.001 (6) | 1.014 (13) | 0.984 (12) | 0.976 (10) | 0.987 (12) | **0.965** (9) |
| 10,000 | 1.003 (9) | 1.006 (9), old | 0.994 (8) | 1.016 (15) | 1.015 (14) | 0.985 (11) |

* The last four columns use the old solver, which is about 0.4% low. The predictions carry a further error of about 0.3 to 0.5% from $M(N)$, not included.
* **Universality survives, with a visible defect at moderate $n$.** The exact fit is rejected ($\chi^2=331$ on 31 cells, mostly Cauchy and small $n$). The defects are about $+1$ bin for densities with a flat top and $-2$ to $-3$ bins
  for the exponential. For the Cauchy the deficit is 1.5, 3.7, 5.4, 11.8 (3) and 10.9 (8) bins. Its share decreases, but these data do not show how fast.
* Where $N\approx1$ the neglected terms add up to $\int|f'|/f$ over the tail, of order $\log n$ (heuristic). That fits the exponential and the size of the Cauchy defect, not its details.
* **Why scaled means differ.** $\mathbb E m/(I(f)n^{2/3})$ at $n=10^4$:

| | Linear | Beta(2,2) | Exponential | Normal | Logistic | Cauchy |
|---|---:|---:|---:|---:|---:|---:|
| Observed | 0.654 (6) | 0.669 (6) | 0.674 (5) | 0.693 (10) | 0.697 (10) | 0.701 (8) |
| Predicted | 0.652 | 0.664 | 0.678 | 0.682 | 0.687 | 0.712 |

  The spread needs no second constant. Each density mixes different $N(x)$, and $M(N)/\sqrt N$ still depends on $N$ there.

**Variance.** Observed over predicted: 1.001 (0.009) for certified fits with $n\ge300$, 1.015 (0.016) for $n\ge1000$. For the old runs with $n\ge1000$ it is 1.007 (0.019), and for $n\ge3000$ alone 1.063 (0.031), which is
2 SE high. The certified run at $n=10^4$ (560 samples) gives $\operatorname{Var}m/n=0.378$ (0.024).

**The constant-rate approximation** is tested by the linear density: the error is 3.7% at $n=30$, 1% at 100, and within 0.9% from 300 on (2 to 3 SE at 300 and 1000, which is also the size of the error of $M(N)$).

## 6. $\kappa$ as a density at zero

[mean-constant.md](mean-constant.md) proves that $\kappa$ is the density at zero of $X=W-u^*$, taking smoothed densities at width $a$ and then $a\to0$. Let $p_N(a)$ be the average density of
$X=(\text{count}-\text{fitted count})/\sqrt N$ on $|x|<a$, and $\varepsilon=N^{-1/2}$.

| $N$ | $M/\sqrt N$ | $p_N(\varepsilon)$ | Difference | $\times\sqrt N$ | $p_N(0.04)$ | $p_N(0.16)$ | $p_N(0.32)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 10 | 0.842 | 0.622 | 0.221 | 0.70 | 0.675 | 0.635 | 0.621 |
| 30 | 0.762 | 0.629 | 0.133 | 0.73 | 0.635 | 0.628 | 0.603 |
| 100 | 0.692 | 0.620 | 0.071 | 0.71 | 0.609 | 0.617 | 0.596 |
| 300 | 0.641 | 0.602 | 0.039 | 0.67 | 0.595 | 0.609 | 0.593 |
| 1000 | 0.605 | 0.584 | 0.021 | 0.66 | 0.585 | 0.604 | 0.590 |

SE about 0.001, 0.001, 0.002, 0.003 and 0.008. $M$ here is measured at least 4 units from the ends.

* **Agreement.** Bin count and density at the scale of one jump approach each other, with difference $\approx0.7/\sqrt N$.
* **Tension to report.** At fixed width the density has nearly converged at about 0.60 for $a=0.16$ and 0.59 for $a=0.32$. Read off without care this gives $\kappa\approx0.6$, above the 0.52 from the counts. Both can hold only if
  the limiting density dips near zero. A dip is visible: at $N=1000$ the density is 0.58 for $|x|<0.02$ and 0.615 near $|x|=0.11$. But below $a\approx0.05$ the jumps still matter, so the limit $a\to0$ is not reached.
* So these data support the identity, give $\kappa\lesssim0.58$ from this side, and **do not confirm 0.52 independently**.

**The identity $m=S$.** The deficit $S-m$ was zero for every certified optimum, more than 350,000 windows and 100,000 samples. For the old solver it was positive in only 12 of 3,200 fits, while 949 of these fits were not optimal.
So $S-m>0$ proves non-optimality, but **$S-m=0$ says little**. It is not a useful test of a solver.

## 7. Contents of the bins

| Observations | Borel | $N=30$ | 100 | 300 | 1000 |
|---|---:|---:|---:|---:|---:|
| 1 | 0.368 | 0.347 | 0.338 | 0.341 | 0.349 |
| 2 | 0.135 | 0.140 | 0.130 | 0.128 | 0.132 |
| 3 | 0.075 | 0.083 | 0.074 | 0.072 | 0.071 |
| 4 | 0.049 | 0.058 | 0.050 | 0.048 | 0.046 |
| 5 | 0.035 | 0.044 | 0.037 | 0.035 | 0.034 |
| more than 10 | 0.246 | 0.204 | 0.267 | 0.282 | 0.277 |

The share of one starts at 1, falls through $1/e$ between $N=10$ and 30, has its minimum near $N=100$ and then rises. The gap to $1/e$ is 0.0311 (0.0007), 0.0268 (0.0006) and 0.0202 (0.0009) at $N=100$, 300 and 1000.
The local exponent grows from 0.13 to 0.23, so **no simple power law holds yet**. With terms $N^{-1/3},N^{-2/3}$ and a free limit, the limit is 0.375 (0.003), and other exponents give 0.358 to 0.398. That contains $1/e=0.368$ and does not test it sharply.
The value 0.350 (0.002) of the old runs at $n=30{,}000$ is in line with this finite-size effect.

## 8. How far the old solver can be trusted

Same samples, both losses minimized over the knots for the ranks found.

| Density | $n$ | Fits | Counts differ | Mean difference (SE) | Relative | Range |
|---|---:|---:|---:|---:|---:|---:|
| Linear | 32 to 256 | 640 | 29 | $-0.02$ to $-0.15$ | $-0.2$ to $-0.7\%$ | $-8$ to 1 |
| Linear | 1,000 | 1000 | 259 | $-0.28$ (0.08) | $-0.39\%$ | $-25$ to 36 |
| Linear | 3,000 | 300 | 121 | $-0.57$ (0.30) | $-0.40\%$ | $-28$ to 53 |
| Linear | 10,000 | 60 | 28 | $-0.24$ (0.61) | $-0.08\%$ | $-17$ to 21 |
| Beta(2,2) | 1,000 | 1000 | 312 | $-0.34$ (0.10) | $-0.36\%$ | $-45$ to 28 |
| Beta(2,2) | 3,000 | 200 | 98 | $-0.87$ (0.27) | $-0.46\%$ | $-29$ to 11 |

Its loss is too large by less than $10^{-4}$ of the total. Variances agree within 2%, shares of one within 0.001 for $n\ge1000$. **Single counts can be off by tens of bins.** Means of the old runs are usable to about half a percent.

## 9. What is proved, assumed, heuristic

* **Proved here or elementary:** formula (1) for linear $f$, joint convexity for fixed ranks, validity of the cell bounds up to rounding, first contact, stationarity.
* **Computed with certificate:** every bin count reported from the new solver, up to rounding. The few windows with an unresolved count (28 of 1499 at $N=1000$, at most 7 at any other rate) enter with the count of the best partition found.
* **Assumed:** existence of the limits $M$, $V$, $\kappa$, $v$. For linear densities they are proved in mean-constant.md and variance-clt.md.
* **Heuristic:** formula (2), the size of the neglected terms, every extrapolation to $N\to\infty$.

## 10. Remarks on other files

* count-law.md: "extrapolating linearly in $n^{-1/3}$ gives 0.58 to 0.68" and "$\kappa\approx0.6$". This form is rejected, and the value is too high.
* count-law.md: the final split audit of countlaw.cpp ("none was left in any run") does not imply optimality. More than a quarter of the fits at $n\ge1000$ are not optimal.
* variance-clt.md: 0.36 as a value of $v$ is too low, as suspected there. The heuristic $C=M/3$ is about 25% too large at $N=10$ to 30.
