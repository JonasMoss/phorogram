# One cross-validation across five pilot families

**The pilot family can be chosen from the data without losing the sharp
histogram constant.** The proof also gives a finite-sample guarantee.
On the root mean integrated squared error scale, cross-validation comes
within $C\sqrt{m/n}$ of a judge who knows the true density and picks the
best of the $m$ pilots separately on every sample.

The [shifted-wave experiment](../sim/linear_time/README.md#comparison-of-pilots) motivates the question.
Shifting a density by a sixteenth of the interval reversed the performance
of two pilot families. We would like to let the data choose between them.
The same observations are used to score the pilots, choose the partition
and fill the histogram.

## A concrete rule

For $n\ge 2$, fix an integer $b\ge 0$ in advance. Set

$$
L=\lfloor\log_2(n^{1/3})\rfloor+b,\qquad G=(L+1)2^L.
$$

For every $J=1,2,4,\ldots,2^L$, put the following five estimates in one
list. Each is a linear estimate $q_j(x)=n^{-1}\sum_i K_j(x,X_i)$.

| Family | Candidate at level $J$ |
|---|---|
| Linear spline | Empirical $L^2$ projection onto continuous linear splines with $J$ equal intervals |
| Cosine series | Constant and first $J$ empirical cosine coefficients in the orthonormal basis |
| Regular histogram | $J$ equal cells with empirical heights |
| Reflected Gaussian | Cosine multipliers $\exp(-(\pi k/(4J))^2/2)$ through $k=\lceil36J/\pi\rceil$, including $k=0$ |
| Bernstein | $M=4J^2$ equal cells. Observation in cell $k$, starting at zero, contributes a $\mathrm{Beta}(k+1,M-k)$ density |

Choose one of the $m=5(L+1)$ candidates minimizing

$$
\operatorname{CV}(j)=\int_0^1 q_j(x)^2\,dx
-\frac{2}{n(n-1)}\sum_{i\ne l}K_j(X_i,X_l).
$$

The ordered pairs matter for asymmetric kernels. Finally find the
histogram closest in squared $L^2$ distance to the selected pilot among
partitions with knots on the $G$-cell grid. Each bin has its empirical
mass. The pilot only guides the partition.

At $n=500$, $b=0$ gives 15 pilots and 12 grid cells. Taking $b=1$ gives
20 pilots and 32 cells, the `Joint` setting in the [phase study](../sim/linear_time/pilot-phase.csv).
At $n=512$ the original $b=0$ schedule already gives those 20 pilots.
The parameter $b$ is fixed in each asymptotic statement.

## Sharp risk

[`five_sharp`](../lean/SharpRisk/FivePilots.lean) constructs measurable
choices before quantifying over the density. For every fixed probability
density $f\in H^1[0,1]$, their histogram satisfies

$$
n^{2/3}\,\mathbb E_f\|\widehat H-f\|_2^2
\ \longrightarrow\
C_{\rm hist}\int_0^1 (f(x)|f'(x)|)^{2/3}\,dx .
$$

This is the [unrestricted empirical histogram oracle's constant](../lean/SharpRisk/Main.lean).
The result is pointwise in $f$ and includes the uniform case, where
the limit is zero. The rule uses at most $G$ bins on every sample.
[`spline_regular_sharp`](../lean/SharpRisk/DyadicPool.lean) gives the
same conclusion for the two-family pool of splines and regular histograms.

**Any orthonormal systems.** [`any_series_sharp`](../lean/SharpRisk/AnySeries.lean)
gives the same conclusion for linear splines pooled with any finite list of
continuous orthonormal systems $e_0,e_1,\ldots$ on $[0,1]$, if
$\sum_{k\le J}e_k(t)^2\le DJ^2$ for all $J\ge1$ and $t\in(0,1]$. The candidate at
level $J$ is the series with the first $J+1$ functions. The Legendre
polynomials $\sqrt{2k+1}\,P_k(2t-1)$ satisfy this with $D=4$, since $|P_k|\le1$ and
$\sum_{k\le J}(2k+1)=(J+1)^2$. [`legendre_sharp`](../lean/SharpRisk/AnySeries.lean)
is the theorem for splines, cosines and Legendre polynomials in one list.
The polynomials are those of mathlib. [Legendre.lean](../lean/GeneralPilot/Legendre.lean)
proves that they are orthonormal and that $|P_k|\le1$ on $[0,1]$.

**Any pool of the six families.** [`six_sharp`](../lean/SharpRisk/AnySeries.lean)
gives the same conclusion for every pool of the five families above and the
Legendre series that contains the linear splines, on any grid with
$G/n^{1/3}\to\infty$.

## What the selection costs

Use $L_j(X)=\|q_j(X)-f\|_2^2$. Write $R_{\rm cv}=\mathbb E L_{\hat j}(X)$
and $R_*=\mathbb E[\min_j L_j(X)]$. The minimum is **inside** the
expectation. The judge can see both $f$ and the realized errors of all
candidates. In particular $R_*\le\min_j\mathbb E L_j(X)$.

For $n\ge2$, [`MenuOK.finite`](../lean/SharpRisk/PooledFinite.lean) gives

$$
\sqrt{R_{\rm cv}}\le \sqrt{R_*}+ C\sqrt{m/n}.
$$

Let $R_G$ be the expected minimum true loss over all empirical histograms on
the grid for this sample. The same theorem gives the bound on the output

$$
\sqrt{R_{\widehat H}}\le \sqrt{R_G}
+2\left(\sqrt{R_*}+C\sqrt{m/n}\right).
$$

The constant depends on $f$ and the common kernel bounds. The proof
does not estimate it numerically. The judge in $R_*$ compares **pilots**.
Ranking pilots by their own errors can differ from ranking the resulting
histograms. These bounds leave open which pool works best at $n=500$.

### How the bound works

1. [`linPilot_error`](../lean/GeneralPilot/Loss.lean) controls the
   shifted CV score $S_j$ and realized loss $L_j$ around the fixed risk
   $M_j=\mathbb E L_j$. The shift is common to all candidates. Set
   $U=\sum_j[(S_j-M_j)^2+(L_j-M_j)^2]/(M_j+1/n)$.
   The moment bound gives $\mathbb E U\le C_0 m/n$.
2. Each absolute deviation is at most
   $d(M_j+1/n)+U/d$ for $0<d<1$. Apply this twice to pass from
   realized loss to score and back. Since $S_{\hat j}\le S_k$ on
   every sample, the comparison holds simultaneously for every $k$.
   [`cv_hindsight_min`](../lean/GeneralPilot/Hindsight.lean) proves
   integrability and gives

   $$
   (1-d)^2 R_{\rm cv}\le (1+d)^2 R_*
       +4(d+C_0/d)m/n.
   $$

3. Put $a=\sqrt{R_{\rm cv}}$ and $c=\sqrt{R_*}$. When $a>c$ choose
   $d=(a-c)/(2(a+c))$ in the bound. Factoring the difference of squares
   gives $(a-c)^2\le32(1+C_0)m/n$. This choice is only for the proof.
   The estimator has no tuning parameter $d$.
4. [`GridFit.attain`](../lean/SharpRisk/FewBins.lean) compares the fitted
   histogram with the grid oracle on each sample by the triangle
   inequality. [`grid_root_bound`](../lean/SharpRisk/PooledFinite.lean)
   transfers this to root risk, including zero risks.

### Why one good family suffices

[`MenuOK.risk`](../lean/SharpRisk/Pooled.lean) permits any benchmark whose
loss dominates at least one candidate's loss on each sample. The already
proved [spline CV rule](../lean/GeneralPilot/Spline.lean) qualifies, even
though its index is random. Its expected loss is $o(n^{-2/3})$ for
each fixed $H^1$ density. With $m=o(n^{1/3})$ the extra squared cost
$m/n$ is also $o(n^{-2/3})$. The pooled pilot therefore satisfies the same
risk condition. The grid is fine enough because $G/n^{1/3}\to\infty$.
[`MenuOK.sharp`](../lean/SharpRisk/Pooled.lean) provides measurable
minimizers at both stages and applies `grid_pilot_sharp`.

A new family need not satisfy a separate approximation theorem.
The general result requires deterministic menus, measurable kernels
with square-integrable columns for all inputs, uniform $L^2$ operator
and adjoint bounds, and squared column norms at most $D_0 n$ on $(0,1]$.
The menu must retain a good benchmark and meet the size condition above.

* [Regular](../lean/GeneralPilot/Regular.lean) proves contraction by
  Cauchy–Schwarz on each cell.
* [Series](../lean/GeneralPilot/Series.lean) handles continuous orthonormal
  systems with multipliers in $[0,1]$. [Cosine](../lean/GeneralPilot/Cosine.lean)
  verifies the system and Gaussian multipliers used here.
* [Stochastic](../lean/GeneralPilot/Stochastic.lean) proves both contractions
  by Jensen and Fubini for bounded nonnegative kernels with unit row
  and column integrals. [Bernstein](../lean/GeneralPilot/Bernstein.lean)
  verifies these integrals by the binomial theorem and an adjacent
  polynomial identity. Its squared column bound is $4J^2$.

## Scope and verification

The theorem uses exact real scores and exact grid minimizers. The numerical
study uses floating point and tolerances for near ties. The regular and
Bernstein pilot proofs use right-closed cells, while the simulation uses
left-closed cells. Endpoint differences have probability zero under a
density. The Gaussian candidate is a finite spectral sum. Computational
cost for the full pool remains open. The linear table-work result for the
spline implementation does not bound the work for all five families.

From the repository root with the pinned Lean toolchain and mathlib cache,

```sh
lake build SharpRisk.AnySeries:olean SharpRisk.PooledFinite:olean
lake env lean oracle/lean/PooledCheck.lean
```

[The audit](../lean/PooledCheck.lean) checks 28 declarations. The only
reported axioms are `propext`, `Classical.choice` and `Quot.sound`.
Tracking issue [#6](https://github.com/JonasMoss/phorogram/issues/6)
proposed fresh-sample and timing comparisons. [They are here](../sim/pools/README.md).
In short: splines, cosines, Legendre polynomials and the Gaussian kernel do as well as all
six families for $n\ge4000$, and at these sizes the grid should be much finer than the theorem's.
