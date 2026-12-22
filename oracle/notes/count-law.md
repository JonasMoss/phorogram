# The law of the oracle bin count

How many bins does the samplewise oracle use for a **specific** density?
This extends [the exponent result](../note/count-growth.pdf) from
$f(x)=1/2+x$ on $[0,1]$ to general densities, and from the order of the mean
to its constant, the variance and the contents of the bins.

**Status.** Current statements, conditions and status are in [theorems.md](theorems.md). Item 4 below is verified in Lean for the
linear density ([statement](../lean/BorelCounts/TotalVariation.lean), [written proof](borel-law.md)). The derivation below is heuristic. The numerical checks are
simulations. Lean covers both orders for the linear density
([scope](../COUNT-LEAN.md)). For [step densities](step-counts.md) it covers the bound $2k-1$ and the uniform law with its mean and variance;
the rest there is a written proof.

Let $m$ be the number of occupied bins minimizing $\int(H-f)^2$ on the
sample, over all interval partitions. Put

$$
I(f)=\int (f|f'|)^{1/3}\,dx
    =\mathbb E\,\bigl|(1/f)'(X)\bigr|^{1/3}.
$$

**Conjecture.** There are universal constants $\kappa,v>0$ such that, for
$f$ smooth on a compact interval, endpoints included, with $\inf f>0$ and $f'\ne0$ almost everywhere,

1. $\mathbb E\,m\sim\kappa\,I(f)\,n^{2/3}$.
2. $\operatorname{Var}m\sim v\,n$. **The density does not enter.**
3. $(m-\mathbb E m)/\sqrt n\to N(0,v)$.
4. The number of observations in a bin has the Borel(1) limit
   $\Pr(K=k)=e^{-k}k^{k-1}/k!$. In particular a share $1/e$ of the
   occupied bins hold exactly one observation.

Items 1 and 4 now have refereed proofs under these conditions and more general ones. Items 2 and 3 have refereed proofs for [linear densities](variance-clt.md) and
for [general densities](variance-general.md), under a condition that covers every density in the table below.
In [regular heavy tails](variance-tails.md) no summability is needed, not even $I(f)<\infty$.

**Correction.** An earlier version asked only for $I(f)<\infty$. That is not enough. On the line,
nearly flat shells of mass proportional to $k^{-a}$ with $1<a<3/2$ each need a bin once
$nk^{-a}$ is large, which gives about $n^{1/a}\gg n^{2/3}$ bins, while steep transitions keep $I(f)$ finite.
[General densities](general-densities.md) gives a sufficient tail condition (Theorem 3) and this
counterexample (Proposition 4), both refereed. Smoothness only
inside a bounded interval is not enough either, since $f$ can have infinite variation near an endpoint.

$I(f)$ is invariant under location and scale. If $f'=0$ on a set of positive
probability there are exact ties between minimizers. See
[the next section](#when-is-the-order-n23).

| Density | $I(f)$ | Closed form |
|---|---:|---|
| $1/2+x$ on $[0,1]$ | 0.990 | $\tfrac34(1.5^{4/3}-0.5^{4/3})$ |
| Beta(2,2) | 1.258 | numerical |
| Exponential | 1.500 | $3/2$ |
| Normal | 1.526 | $(2\pi)^{-1/3}\,3^{2/3}\,\Gamma(2/3)$ |
| Logistic | 1.630 | $2^{-1/3}B(2/3,2/3)$ |
| Cauchy | 2.131 | numerical |

## When is the order $n^{2/3}$?

Let $m^-$ and $m^+$ be the smallest and largest occupied counts among the
minimizers (or in the limit of vanishing tolerance, as in the draft).
The exact statements are in [theorems.md](theorems.md). In short:

- **Lower bound.** If $f$ has a nonzero derivative on a set of positive probability, $m^-$ has order at least $n^{2/3}$.
  No other condition is needed ([proof](general-densities.md), [every density on the line](../reviews/lower-bound-referee.md)).
- **Upper bound and limit.** Under condition (T) both counts satisfy $m^\pm/n^{2/3}\to\kappa I(f)$ almost surely
  ([proof](limit-theorem.md)). Bounded variation on a bounded interval is enough. In particular $H^1$ on a bounded interval suffices,
  also if $f$ reaches zero.
- **Necessity.** For a density with one mode the exact conditions are [known](tail-criterion.md). For general densities they are open.
- **Step densities** (partitions of the interval carrying $f$). $m^-\le2k-1$ for $k$ pieces, and $m^+$ has order $\sqrt n$.

So among piecewise $C^1$ densities with finitely many pieces on a bounded interval, with $f'$ bounded, the count has order $n^{2/3}$
if and only if $f$ is **not a step density**.

**What the finite integral is for.** $I(f)$ is the constant in front of
$n^{2/3}$, as a sum over all places. If it diverges, $m^-/n^{2/3}\to\infty$ in probability. If it is finite, the count can still
be larger than $n^{2/3}$, see the correction above. Neither case affects the
verified bound for the linear density, where $I(f)=0.99$.

**On the line $H^1$ is not enough** for $I(f)<\infty$. A smooth density with tail
$1/(x\log x(\log\log x)^2)$ is in $H^1$, but there
$(f|f'|)^{1/3}\asymp x^{-1}(\log x)^{-2/3}(\log\log x)^{-4/3}$ is not integrable. The
risk constant $\int(f|f'|)^{2/3}$ is still finite, while the count grows faster than $n^{2/3}$. See
[heavy tails](heavy-tail-counts.md) for the orders.

| Density | $m^-$ | $m^+$ | Status |
|---|---|---|---|
| Linear | $n^{2/3}$ | $n^{2/3}$ | Verified in Lean |
| (T) holds and $I(f)>0$ | $\sim\kappa I(f)n^{2/3}$ | $\sim\kappa I(f)n^{2/3}$ | Written proof, refereed |
| Uniform | $1$ | mean $\sim\sqrt{\pi n/2}$ | Exact law, mean and variance [verified in Lean](step-counts.md#formalization) |
| Step density, piece probabilities $p_i$ | at most $2k-1$ | mean $\sim\sqrt{\pi n/2}\sum\sqrt{p_i}$ | Bound [verified in Lean](step-counts.md#formalization), mean by hand |

**Uniform density.** Zero loss requires every knot $t$ to satisfy
$P_n([0,t))=t$, and any set of such knots has zero loss. Thus $m^-=1$, and $m^+$ is
one plus the number of interior solutions. A solution at $t=k/n$ needs exactly $k$
observations before it, so

$$
\mathbb E\,m^+=\sum_{k=1}^n\Pr\{\mathrm{Bin}(n,k/n)=k\}\sim\sqrt{\pi n/2}.
$$

The limit law of $m^+/\sqrt n$ is Rayleigh (the local time of a Brownian
bridge), not normal. For $n=100$ the exact mean is 12.2.

The exact law is that of a birthday problem: $m^++1$ is distributed as the
first repeated birthday with $n$ days.

**Step densities.** [The theorem](step-counts.md) gives $m^-\le2k-1$ on every sample for $k$ pieces and partitions of $[0,1]$ (on the line $2k+1$),
$m^+/\sqrt n\Rightarrow\sum\sqrt{p_i}R_i$ with independent Rayleigh variables, and
$\operatorname{Var}m^+\sim(2-\pi/2)n$ for every step density.

**Between the two.** If a fit has $M$ independent local windows, it has about
$\sqrt{nM}$ level crossings: $M\asymp n^{1/3}$ gives $n^{2/3}$ and $M\asymp1$ gives
$\sqrt n$. A density proportional to one plus the Cantor function has
$f'=0$ almost everywhere without being a step density. With $d=\log2/\log3$
the same balance suggests the exponent $2d/(2d+1)\approx0.558$. This is untested. Theorem A only gives $o(n^{2/3})$ here.
So $I(f)=0$ does not by itself imply $\sqrt n$ outside the piecewise $C^1$ class.

## Derivation

**Local units.** Write $g=|f'(x)|$. With $n$ times the loss, a bin of width
$h$ near $x$ costs $n g^2h^3/12$ plus $f(\Delta W)^2/h$. The two terms balance
at the length

$$
\ell(x)=\left(\frac{f}{n g^2}\right)^{1/3},\qquad
N(x)=nf\ell=n^{2/3}f^{4/3}g^{-2/3},
$$

where $N$ is the number of observations per unit length. In these units the
problem is the same everywhere: a compensated Poisson path $Z$ with jumps
$\varepsilon=N^{-1/2}$ and the cost in
[the Brownian problem](brownian-constant.md).

**Knots are level crossings.** Let $u$ be the discrepancy of the fitted CDF.
At a knot $Z=u$. If the fitted and empirical CDFs meet strictly inside a bin on which $f$ is strictly monotone,
there is a nearby split with a strict gain, by equation (split) of the
[draft](../note/count-growth.tex). A bin across an extremum of $f$ can be an exception, a lower-order effect. So the bins are the stretches between
successive meetings. On the scale of single observations $u$ is flat and
$Z$ drifts down at unit speed (in units of one observation), so the number of
passages through a level equals the local time there. Per unit of length this gives

$$
\frac{1}{\varepsilon}\,L(Z-u)\approx \kappa\sqrt{N(x)},\qquad
\kappa=\lim_{T\to\infty}\frac{\mathbb E\,L_T^0(W-u^*)}{T},
$$

where $u^*$ is the optimal curve of the Brownian problem. This is the same
local time that Lemmas 1 and 2 of the draft bound from above and below.

**Mean.** Sum over the $dx/\ell$ units:
$\int\kappa\sqrt N\,dx/\ell=\kappa n^{2/3}\int f^{2/3}g^{-1/3}\,g^{2/3}f^{-1/3}\,dx
=\kappa n^{2/3}I(f)$.

**Variance.** Distant units are nearly independent, and one unit contributes
$vN(x)$, where $v$ includes the covariances with its neighbours. The sum is $v\int N\,dx/\ell=v\int nf\,dx=vn$, since $N/\ell=nf$.
The derivatives cancel exactly. Fixing the sample size changes nothing at this
order. Adding a linear drift to $W$ changes the cost of every partition of a window with fixed ends by the same
constant, so the local time is independent of the increment of $W$ over the window. See the proofs for
[linear](variance-clt.md) and [general](variance-general.md) densities.

**Contents of a bin.** Between two meetings the path $N(t)-t$ leaves a level
and first returns to it. A return at time $k$ needs exactly $k$ observations.
The return probabilities $u_k=e^{-k}k^k/k!$ have generating function
$1/(1-T(s/e))$, where $T(z)=ze^{T(z)}$ is the tree function. The renewal
identity then gives $T(s/e)$ for the first return, which is Borel(1). Its tail
is $(2\pi)^{-1/2}k^{-3/2}$, with infinite mean. This agrees with $n/m\asymp n^{1/3}$.

## What a proof would need

- **Bounds for other densities.** [Proved](general-densities.md) with zeros and tails, under the condition in [theorems.md](theorems.md).
- **Existence of $\kappa$.** [Proved](mean-constant.md): $u\to u^*$, $u^*$ is almost surely unique, and the local times converge along curves
  that depend on the path. Written and refereed, not formalized.
- **Borel limit.** [Proved](borel-law.md) for the linear density and verified in Lean, uniformly over minimizers and in
  total variation. It does not need the previous step.

## Simulation

![Counts, scaled counts, variances and bin contents](../sim/countlaw/countlaw.png)

The [data](../sim/countlaw/runs.csv) hold 15,284 oracle fits over six densities
and 284 fits to a kernel pilot. Bars in the figure are two standard errors.

**Normal density.**

| $n$ | Mean bins | SD | Central 95% | Share with one observation |
|---:|---:|---:|:---:|---:|
| 100 | 27.8 | 6.1 | 17 to 42 | 0.47 |
| 300 | 55.7 | 11.1 | 36 to 79 | 0.41 |
| 1,000 | 117 | 19 | 81 to 156 | 0.38 |
| 3,000 | 224 | 29 | 170 to 283 | 0.36 |
| 10,000 | 491 | 57 | 381 to 614 | 0.35 |

**Mean: supported, constant not settled.** At $n=10^4$ the raw means differ by a
factor 2.3 between densities. After division by $n^{2/3}I(f)$ they lie between
0.65 and 0.70. The remaining differences are statistically significant. The scaled mean is still
falling with $n$, and reaches 0.613 (SE 0.011) at $n=30{,}000$ for the linear
density. A linear extrapolation in $n^{-1/3}$ does not fit. The better estimate comes from the
[local model](local-model.md): $\kappa\approx0.52$, with statistical error 0.01 and about $\pm0.04$ for the form of the
extrapolation. At $n=10^4$ that one model predicts all six means within 1.7%. For $n\le3000$ the Cauchy lies 3 to 5% below it.

**Variance: strong support.** $\operatorname{Var}m/n$ is close to the same value for every
density. Pooled over densities it rises slightly, from 0.348 (SE 0.006) at $n=100$ to 0.392 (SE 0.012) for $n\ge3000$, and the
[local model](local-model.md) gives $v=0.375\pm0.015$. A useful rule is $\mathrm{SD}(m)\approx0.6\sqrt n$.
The first runs at $n=10^4$ (60 replicates) disagreed between densities, with
0.64, 0.56 and 0.22 for linear, exponential and Beta(2,2). A fresh
replication of those three cells with 240 samples each gave 0.35, 0.39 and 0.37
(homogeneity $\chi^2=0.8$ on 2 df). The data file pools both.

**Shape.** Standardized counts for $n\ge1000$ have skewness 0.29 and excess
kurtosis 0.06 before the replication was added, and 95.2% lie within 1.96 SD.
Convergence to the normal is visible but incomplete.

**Contents: close to Borel(1).** At $n=10^4$ the average shares with 1, 2 and 3
observations are 0.349, 0.133 and 0.075. The limits are 0.368, 0.135 and 0.075.
The share with more than ten is 0.253 against 0.246.

**A pilot in place of the oracle.** For the normal, minimizing the distance to a
Gaussian KDE with bandwidth $1.06\,n^{-1/5}$ on the same sample gives about 20%
more bins: ratios 1.20, 1.22 and 1.18 at $n=1000$, 3000 and $10^4$ (SE 0.01,
0.02, 0.03). The heuristic predicts the same limit, because the pilot error is
of smaller order than the local noise $n^{-1/3}$. The margin is only
$n^{-1/15}$, so no convergence is expected at these sizes, and none is seen.

## Solver and checks

[countlaw.cpp](../sim/countlaw/countlaw.cpp) moves knots continuously between
observations. It runs an exact shortest path on a coarse set of sites, then
refines in a shrinking tube around the current solution to a resolution far
below $n^{-2}$. The refinement is a heuristic, so it can stop in a local minimum.

- On the 640 samples of the [exact grid study](../sim/compact-fine.cpp) the mean
  counts differ by at most 0.6%, and 35 counts differ in total.
- Four search settings on 16 samples at $n=10^4$ gave mean counts from 334.6 to 336.9.
- A final audit offers every bin a further split. None was left in any run. This does **not** show that a fit is optimal: against a certified
  solver, more than a quarter of the fits at $n\ge1000$ are not. Counts are about 0.4% too low on average, and single counts can be off by tens.
  Means, variances and shares are reliable at that level ([local-model.md](local-model.md), section 8).
- The scaled risk rises towards 0.21, near the
  [Brownian constant](brownian-constant.md) 0.219, which was computed by other code.
- Empty bins in the far Cauchy tail are near-duplicate knots at rounding level.
  They are excluded from $m$.

From `sim/countlaw`, with Rtools on the path:

```sh
g++ -O3 -fopenmp -static countlaw.cpp -o countlaw.exe
./countlaw.exe check > check.csv
./countlaw.exe run normal 1000 600 77 > normal.csv
./countlaw.exe run normal 1000 200 77 1.06 > pilot.csv
python analyze.py countlaw runs.csv
Rscript plot.R countlaw.png countlaw_summary.csv runs.csv
python flat.py
g++ -O3 -fopenmp -static steps.cpp -o steps.exe
./steps.exe 400 1200 2
```
