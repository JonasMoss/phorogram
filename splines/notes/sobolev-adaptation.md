# Penalized selection without a supplied Sobolev order

[Ordinary theory](ordinary-sobolev.md) · [Fixed-order oracle proof](sobolev-oracle.md) ·
[R implementation](../sim/sobolev_adapt.R) · [Checks](../sim/sobolev_adapt_check.R)

This section continues the [penalized construction](ordinary-sobolev.md#4-penalized-selection-and-adaptation).
All candidate grids are specified before seeing the data. The separate
[plug-in construction](ordinary-sobolev.md#3-knot-density-for-a-fixed-generator)
places knots by quantiles of an estimated intensity and ends with one fit.

There are two distinct goals. We can **keep a given generator** and
retain its sharp knot-design constant while adapting to rougher targets.
Alternatively we can **select the polynomial degree as well** and
attain the minimax rate for every fixed positive Sobolev order. Both
arguments use the same empirical penalty. Neither estimates a smoothness
index as an intermediate step.

## 1. Two results

Use the assumptions, estimator conventions and $L^2(dx)$ loss of the
[ordinary theory](ordinary-sobolev.md). For every candidate space $V$ fit
the empirical least-squares projection $\widetilde f_V$. Choose the
smallest score with deterministic tie-breaking,
$$
 S_V=-\|\widetilde f_V\|_2^2+\frac2n P_n K_V,\qquad
 K_V(x)=\sum_{i=1}^{\dim V} e_i(x)^2
$$
for any orthonormal basis of $V$. Return either the raw fit or its
projection onto all square-integrable densities. The entire sample is
used throughout.

**Theorem A (fixed generator).** Fix any one of the order-$s$ generators
in the ordinary theory, including histograms. Construct the original
block candidates at $r_s=n^{1/(2s+1)}$ and the same level cap
$L=\max(2,\lceil(\log(en))^{1/6}\rceil)$. Add only the regular grids
with
$$
 k=2^j,\qquad Lr_s<k\le n.
$$
There are at most $\log_2 n+1$ additions. No input depends on $t$ or
the radius of a Sobolev ball. For every fixed $t>0$ and finite $R$,
put $\beta=\min(t,s)$. For either output,
$$
 \boxed{\displaystyle
 \sup_{f\ {\rm density},\ \|f\|_{H^t}\le R}
 \mathbb E_f\|\widehat f-f\|_2^2
 \le C_{t,R,s,G,\mathcal A}\,n^{-2\beta/(2\beta+1)} .}
 \tag{1}
$$
The constant may depend on the indicated quantities. This achieves
the minimax order for every $0<t\le s$ with no logarithmic loss. For
any single fixed $f\in H^t$, $0<t<s$, the risk is even
$o(n^{-2t/(2t+1)})$.

For each fixed density $f\in H^s$ **all the conclusions of Theorem 4**
of the ordinary theory still hold. In particular the scaled squared
loss of either estimator converges in $L^1$ to
$$
 \mathcal C_f=\frac{2s+1}{2s}
 \int(2sC_s|\mathcal L f|^2)^{1/(2s+1)}f^{2s/(2s+1)}.
$$
The extra grids have vanishing selection probability in this regime.
The original intensity convergence, including its qualifications at
zeros, survives. This is a result for the empirical score selector,
separate from the derivative count pilot.

**Theorem B (choosing polynomial order).** A second estimator uses only
equal dyadic grids, $1\le k=2^j\le n$. On each include ordinary
maximally smooth polynomial splines of order $d=1,\ldots,D_n$ (degree
$d-1$), where $D_n\to\infty$ and $D_n=n^{o(1)}$. Order one means
histograms. For example take $D_n=1+\lceil\log\log(e^e+n)\rceil$.
Minimize the same score. For every fixed $t>0$,
$$
 \boxed{\displaystyle
 \sup_{f\ {\rm density},\ \|f\|_{H^t}\le R}
 \mathbb E_f\|\widehat f-f\|_2^2
 \le C_{t,R}\, n^{-2t/(2t+1)} .}
 \tag{2}
$$
Here the schedule is fixed once for all. A fixed cap $D$ instead
gives (1) with $s=D$. This second construction targets minimax rates.
A higher-order fit can beat a lower-order bias constant, so (2) carries
no claim of equality to a particular generator's oracle constant.

## 2. Proof of the adaptive bounds

Write $P_V$ for population orthogonal projection, $P_f$ for expectation
under the density and $\nu=P_n-P_f$. Define
$$
 b_V=\|f-P_Vf\|_2^2,\quad \tau_V=P_f K_V,\qquad
 C_V=b_V+\tau_V/n.
$$
Then $C_V$ exceeds the actual deterministic-grid raw risk by
$\|P_Vf\|^2/n\le R^2/n$. Put
$u=n^{1/(2\beta+1)}$ and $\rho=u/n$ with $\beta=t$ for (2).
All estimates below are for each fixed $t,R$, uniformly over the
corresponding ball. The two collections each have $n^{o(1)}$ members.

**Comparison space.** For Theorem A with $t<s$, choose an added
dyadic size in $[u/2,u]$, possible eventually since $u/(Lr_s)\to\infty$.
For $t\ge s$ take the original block candidate with level one everywhere.
For Theorem B choose a dyadic size in $[u/2,u]$ and fixed order
$\lceil t\rceil$, eventually available. For a fixed cap truncate that
order at the cap. Call this space $V_0$. It is used only in the proof.
The regular-grid bounds imply $C_{V_0}=O_R(\rho)$.

**Evaluation and covariance.** Let $M_V=\sup_x K_V(x)$ in the essential
sense. For the block spaces $M_V\le r_s n^{o(1)}$ by the inverse
inequality in the [oracle proof](sobolev-oracle.md). For fixed-order
regular grids $M_V\lesssim k$. For polynomial order $d$ the bound
$M_V\le k d^2$ follows by relaxing continuity on the cell containing
$x$. Indeed the orthonormal Legendre basis on a unit cell has squared
values bounded by $2j+1$ in degree $j$ (the ordinary Legendre
polynomials are bounded by one on $[-1,1]$). Equivalently the last
bound follows from their integral representation as averages of
$(x+i\sqrt{1-x^2}\cos\theta)^j$ over $0\le\theta\le\pi$, whose modulus
is at most one. The identity follows by expanding the generating
function $(1-2xz+z^2)^{-1/2}$ or integrating the geometric series.
Thus always $M_V\le n^{1+o(1)}$.

Choose $p=2$ for $t<1/2$, $p=4$ for $t=1/2$ and $p=\infty$ for
$t>1/2$ with $1/\infty=0$. Then $\|f\|_p\le C_{t,R}$ by ordinary
one-dimensional Sobolev embedding. At the borderline one can see
the $L^4$ bound directly by extending to the line, using
Hausdorff–Young and bounding the Fourier $L^{4/3}$ norm by the
$H^{1/2}$ norm via Hölder. Crucially
$$
 1/p<1/(2\beta+1).
 \tag{3}
$$
For any bounded $v$,
$P_f v^2\le C_R\|v\|_\infty^{2/p}\|v\|_2^{2-2/p}$ by Hölder.
In particular the covariance of a single empirical basis vector
has operator norm at most $C_R M_V^{1/p}$, by evaluating unit
directions in $V$.

**The quadratic fluctuation.** Let $\xi_V=\widetilde f_V-P_V f$.
The centered basis vector has squared norm at most $4M_V$ and
expected squared norm at most $\tau_V$. Expanding diagonal and
off-diagonal terms of the squared sample average gives
$$
 \operatorname{Var}(\|\xi_V\|^2)
 \le C_R\left(\frac{M_V\tau_V}{n^3}
           +\frac{M_V^{1/p}\tau_V}{n^2}\right).
$$
Indeed different unordered pairs are uncorrelated by centering, and
the second moment of the inner product of independent copies is at
most covariance operator norm times covariance trace. The diagonal
bound uses the fourth moment. Also
$\operatorname{Var}(\nu K_V/n)\le M_V\tau_V/n^3$.
Both variances are at most $n^{1/p+o(1)}C_V/n$.
Keeping the actual trace in this bound is important for the fine grids.

**The linear fluctuation.** Center the score by the common random
quantity $\|f\|_2^2+2\nu P_{V_0}f$. The variable part involves
$v=P_{V_0}f-P_Vf$, with $\|v\|_2^2\lesssim C_V+\rho$.
We claim
$$
 \operatorname{Var}(\nu v)\le n^{1/p+o(1)}(C_V+\rho)/n .
 \tag{4}
$$
If $p=\infty$ this is immediate. In Theorem B the two grids are
nested even when the polynomial degrees differ. The difference is
piecewise polynomial on the finer grid of degree at most $D_n-1$.
The cell bound gives $\|v\|_\infty^2\le n^{1+o(1)}\|v\|_2^2$, proving
(4). In Theorem A with finite $p$ we necessarily have $t<s$.
For an added grid the two spaces are nested because the generator
and initial space are fixed. Use the inverse bound on the finer one.
For an original block grid, no common-refinement estimate is needed:
$$
 \|v\|_\infty^2\le 2R^2(M_{V_0}+M_V)
 \le u n^{o(1)}\le n^{1+o(1)}(C_V+\rho).
$$
Apply the displayed Hölder bound to obtain (4).

**The selection step.** For either the actual squared loss or the
centered score, the difference from $C_V$ is a centered fluctuation
$Z_V$ plus a deterministic error bounded by $R^2/n$. Indeed the
loss is $b_V+\|\xi_V\|^2$ and the centered score is
$$
 b_V+2\nu v-\|\xi_V\|^2+2P_nK_V/n.
$$
Both fluctuations have variance at most
$n^{1/p+o(1)}(C_V+\rho)/n$. Use
$(|z|-\eta a)_+\le z^2/(\eta a)$ for $a>0$ and
$\eta=1/\log(en)$. Summing over the collection for both quantities
gives a single random remainder $Z\ge0$ satisfying
$$
 \left|\text{loss or centered score}-C_V\right|
 \le\eta(C_V+\rho)+Z\quad\text{simultaneously},\qquad
 \mathbb E Z\le n^{-1+1/p+o(1)}=o(\rho)
$$
by (3). Minimization therefore yields
$$
 (1-\eta) C_{\widehat V}
 \le (1+\eta)\min_V C_V+2\eta\rho+2Z .
$$
In particular $\mathbb E(C_{\widehat V}-\min C_V)=o(\rho)$ and
$\mathbb E|\|\widetilde f_{\widehat V}-f\|^2-\min C_V|=o(\rho)$.
Comparison with $V_0$ proves the rates with no logarithmic factor.
Projection can only reduce loss. The [Sobolev lower bound](ordinary-sobolev.md)
matches these rates in their respective minimax regimes for balls
of radius strictly greater than the norm of the uniform density.

**Individual rough targets.** In Theorem A with fixed $f\in H^t$,
$t<s$, compare instead to a dyadic grid of size between $\epsilon u/2$
and $\epsilon u$ for any fixed $0<\epsilon<1$. It is eventually
available. The fixed-target approximation result gives $b_V=o(\rho)$
for fixed $\epsilon$, and $\tau_V/n\lesssim\epsilon\rho$ by the
inverse bound. Send $\epsilon$ to zero after the sample-size limit.
This proves the asserted little-oh risk.

## 3. Why the sharp constant survives in Theorem A

Set $t=s$, so $\rho=r_s/n=r_s^{-2s}$. On regular grids with
$k\to\infty$, $\tau_V/k\to\int f=1$ by the fixed-design trace result.
Thus all added grids have $C_V/\rho\ge L/2$ eventually, uniformly
for this fixed density. The block minimum divided by $\rho$ tends
to $\mathcal C_f$ by the [block oracle proof](sobolev-oracle.md).
The selection bound above now proves that both the scaled selected
$C_{\widehat V}$ and the scaled raw loss converge in $L^1$ to
$\mathcal C_f$. The probability of selecting an added grid tends to
zero, and the expected scaled raw loss on that event tends to zero by
uniform integrability. With ties resolved in favor of the original
search, on the complementary event the selected fit coincides with
the original block fit. Projection reduces loss, so its $L^1$ limit
and all convergence-in-probability assertions for knots carry over.

For completeness, even the weighted expected intensity discrepancy
$\mathbb E\int_{\{f>0\}} f|Q-a_f|$ still tends to zero. On the added
event, the integral is at most $k/r_s+\int f a_f$ and
$k/r_s\le2C_V/\rho$. Use the preceding $L^1$ convergence and vanishing
selection probability. Here $Q$ is measured in units of $r_s$, not
the selected cell count.

## 4. Interpretation

An estimator can adapt to an unknown smoothness class without
identifying a unique true smoothness index. The classes are nested,
and even a very smooth density can contain narrow features. A large
selected count is evidence about the approximation and sampling tradeoff
at this sample size, not a consistent measurement of an exponent.
The guaranteed rates concern fixed $t,R$ as $n$ grows. The construction
does not give a sharp minimax constant or simultaneous sharp knot laws
across approximation orders.

## 5. A small paired experiment

[Script](../sim/sobolev_adapt_run.R) · [draws](../sim/sobolev_adapt_runs.csv) ·
[Order selector](../sim/sobolev_orders.R)

Each row averages 200 independent draws of size 1,024. All three
methods use each draw and the same penalty. Block is the original
linear spline selector with the default order-two resolution. Adaptive
linear is Theorem A. Adaptive order is Theorem B with its default
cap of three at this sample size. The latter changes both the space
and the grid menu, including one-span models. It does not use the
block grids. The final three columns count its selected orders.

| Target | Block MISE | Adaptive linear | Adaptive order | Histogram | Linear | Quadratic |
|---|---:|---:|---:|---:|---:|---:|
| Uniform | 0.00481 | 0.00481 | 0.00263 | 149 | 31 | 20 |
| Quadratic bump | 0.00652 | 0.00652 | 0.00438 | 6 | 36 | 158 |
| Two peaks | 0.04977 | 0.01551 | 0.01193 | 2 | 20 | 178 |
| Jump | 0.06757 | 0.04672 | 0.02767 | 173 | 11 | 16 |
| Pole | 0.03266 | 0.03652 | 0.03452 | 2 | 24 | 174 |

The bump is $1/2+3x(1-x)$. The peaks are an equal mixture of
Beta$(6,20)$ and Beta$(20,6)$. The jump has mass $0.8$ uniformly
on $[0,0.37]$ and $0.2$ uniformly on the rest. The pole is
$0.75x^{-1/4}$, still in ordinary $L^2$. No weight was fitted.

The adaptive linear procedure left both the uniform and bump fits
unchanged on all draws. It switched to an added grid on 100% of
two-peak draws, 98% of jump draws and 26.5% of pole draws. In that
last setting its mean loss rose about 12%. The order selector also
lost to the original block fit there. Its frequent quadratic choice
on the pole illustrates why selected order should not be read as
an estimated Sobolev index. This single-size experiment checks behavior,
not an asymptotic rate.

### Reproduction

~~~r
source("sim/spline_knots.R")
source("sim/sobolev_select.R")
source("sim/sobolev_adapt.R")
source("sim/sobolev_orders.R")
linear <- sobolev_adapt(x, "linear")
automatic <- sobolev_orders(x)
automatic$selection
sobolev_density(automatic, seq(0, 1, length.out=201))
~~~

The new fine-grid scores use banded factorization and selected entries
of the inverse Gram matrix. No dense $n$ by $n$ inverse is needed for
these grids. The original block spline search still enumerates designs.
The order selector uses polynomial root finding when projecting higher
orders onto densities. Its numerical implementation is intended for
modest orders. The [checks](../sim/sobolev_adapt_check.R) compare the
scores to independent dense computations through order six and verify
mass after projection. The theorems are written proofs for the exact
mathematical estimators and have not been formalized in Lean.
