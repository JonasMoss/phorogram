# A minimum width on the scale of a useful bin

Research draft. The rate argument below is separate from the proposed
Brownian limit. The limit argument gives bounds at a possible corner,
and an exact loss constant under a differentiability condition. Neither
argument has been independently refereed.

## Why change the question?

For a smooth nonflat density the squared bias of bins of length $l$
is of order $l^2$, the integrated variance of order $1/(nl)$. Balance
gives $l\asymp n^{-1/3}$. In [How much to charge](width-optimal-price.md)
we asked how much it costs to let a best-fitting partition search on
a much finer scale. If $w_n=o(n^{-1/3})$, a typical useful bin contains
a diverging number of disjoint places for a shortest bin. Its extreme
noise gain has a logarithmic leading term. That assumption is doing
statistical work. It also simplifies the maths by making ordinary noise
and the bias–noise cross term lower order.

Here $n^{1/3}w_n\to c\in(0,\infty)$. Ordinary noise, extremes, bias
and the cross term all survive. At $c=1$ the old logarithm is zero, and
at $c>1$ it is negative. Neither gives a prescription here. The width
floor alone controls the rate. A penalty can still change the constant.

### What is attributable to Rozenholc, Mildenberger and Gather?

The sources checked are the uploaded [Birgé and Rozenholc (2006)](https://doi.org/10.1051/ps:2006001)
and Rozenholc, Mildenberger and Gather (RMG), *Combining Regular and
Irregular Histograms by Penalized Likelihood*, discussion paper 31/2009
(`31.pdf`, printed pages below). The [journal article](https://doi.org/10.1016/j.csda.2010.04.021)
appeared in 2010. Equation numbers here refer to the report.

* BR, p. 26, (1.1)–(1.2), select among **equal-width** histograms with
  $1\le D\le n/\log n$, subtracting $D-1+(\log D)^{5/2}$ from log likelihood.
  Their p. 25 and §4.4 (p. 41) discuss the multiplicity cost of irregular
  partitions, drawing on Birgé and Massart's Gaussian selection analogy.
* RMG, p. 4, (5)–(6), optimise the regular criterion and an irregular
  criterion with an extra $\log\binom{n-1}{D-1}$, then keep the larger
  penalised log likelihood. Double both penalties on our $2\ell$ scale.
  Their irregular candidates have observation endpoints. Section 4
  (pp. 9–10) uses dynamic programming on coarsenings of a finest grid.
  The greedy proposal of $\lfloor\max(n^{1/3},100)\rfloor$ initial
  bins when below $n$ controls cubic computation. It imposes no width floor.
* RMG, pp. 12–13, compare B, R and CV on that data grid without a
  minimum, then with a floor of sample range times $(\log n)^{3/2}/n$,
  then on coarsenings of a regular grid of $\lfloor n/(\log n)^{3/2}\rfloor$
  cells. On pp. 10 and 13 they trace the fixed-grid condition of order
  $(\log n)^2/n$ to Castellan (1999, 2000) and Massart (2007).
  The constrained experiment falls in our small-relative-width regime
  on unit support, but the candidate sets differ.
* The [earlier price note](https://github.com/JonasMoss/phorogram/blob/65f49b56d43bfd26cff3d28d2bca3ea0179f229c/oracle/notes/price-per-bin.md)
  uses an imposed $1/n$ floor. This is a separate benchmark. Neither
  uploaded source prescribes it or our $c n^{-1/3}$ floor as its
  recommended irregular method.
* The [manual](https://github.com/cran/histogram/blob/master/man/histogram.Rd#L155-L163)
  and [irregular code](https://github.com/cran/histogram/blob/master/R/histogram.irregular.R#L43-L75)
  of the CRAN mirror (version 0.0-25) use a data-grid width floor of
  sample range divided by $G=g_1 n^{g_2}(\log n)^{g_3}$. With no
  supplied breaks the data-grid defaults are $(1,1,\infty)$, disabling
  that floor for ordinary sample sizes. The [greedy step](https://github.com/cran/histogram/blob/master/R/histogram.irregular.R#L234-L241)
  uses a separate cap based on the initial grid size. Cut candidates
  remain discrete, so disabling the floor does not allow arbitrary
  shrinking around a singleton.
* On a unit sample range, controls $(1,1,0)$ impose $1/n$ and
  $(1/c,1/3,0)$ impose $c n^{-1/3}$. Neither reproduces our continuous
  search automatically. The package calls in the earlier
  [comparison script](https://github.com/JonasMoss/phorogram/blob/65f49b56d43bfd26cff3d28d2bca3ea0179f229c/oracle/sim/lscount/check.R)
  do not explicitly set these controls. Matching selected counts on
  a finite set of samples does not identify the admissible family.

## 1. Rate without a critical-price expansion

Use the [power score and divergence](power-penalties.md), so $D_0$ is
twice KL, $D_1$ is integrated squared error and
$\phi_\alpha''(t)=2t^{\alpha-1}$. Assume iid data on $[0,1]$ from a
positive continuous density, piecewise $C^{1,\eta}$ on finitely many
pieces, each flat or with $0<a\le |f'|\le A$. At least one piece slopes.
Take any fixed $\alpha,\gamma\ge0$. All real cuts are allowed with
width at least $w=w_n$. Fit empirical heights $g_I=N_I/(n|I|)$.

**Rate statement.** Even $w\asymp n^{-1/3}$ suffices. For a measurable
fit within $o_P(n^{1/3})$ of maximising
$$
Q_\alpha-\lambda W_\alpha,\quad Q_\alpha=n\int\phi_\alpha(g),\quad
W_\alpha=\sum_I g_I^\alpha(1-N_I/n),
$$
uniformly over bounded nonnegative prices, $D_\gamma(f,g)=O_P(n^{-2/3})$
and $n^{2/3}D_\gamma$ is bounded away from zero with high probability.
The same order holds for the oracle choosing the best true loss from
the unpenalised best fits at each count. This includes zero price and
fixed-cut LOO by the expansion in [§6](power-penalties.md), with price 2
for the latter. It does not cover refitting the cuts in each fold.

**Proof.** Write $L=1/w$, $p_I=P(I)$, $\bar f_I=p_I/|I|$,
$Z_I=(N_I-np_I)/\sqrt{np_I}$, and $B=n\int(f-\bar f)^2$.
Uniform relative count error is $O_P(\sqrt{\log n/(nw)})=o_P(1)$
by Bernstein and a fine deterministic grid. All powers have curvature
bounded above and below on the resulting height range. Uniformly,
$$
\sum Z_I^2=O_P(L),\qquad
\left|\int (\phi'_\alpha(f)-\phi'_\alpha(\bar f))\,d(N-nP)\right|
\le O_P(\sqrt{BL}).
$$
Indeed use dyadic length cells of size $l\ge w$ and intervals of
length $[l,2l)$ starting there. At most one disjoint bin uses a cell.
The largest absolute centred count of a subinterval of its triple
cell divided by $\sqrt{nl}$ has bounded second moment by conditioning
on the triple-cell count and using the empirical CDF inequality.
There are $O(L)$ such cells summed over scales. Integration by parts
on a sloping bin costs at most the cell maximum times $C\sqrt{nl^3}$,
and $nl^3\lesssim B_I$ there. Use Cauchy–Schwarz. Flat bins cost zero.
For a bin crossing a junction use the layer-cake bound of
[Fit then count, §3](fit-then-count.md), $O_P(\sqrt{B_I}\log n+\log n)$
per bin. The additive logarithm is absorbed since $B\gtrsim L$:
Jensen on a fixed sloping subinterval cut into at most $L+2$ parts
gives $B\gtrsim n/L^2\asymp L$.

After subtraction from the common baseline
$\sum_i\phi'_\alpha(f(X_i))-n\int(f\phi'_\alpha(f)-\phi_\alpha(f))$,
the fitted cost is exactly
$$
nD_\alpha(f,\bar f)-nD_\alpha(g,\bar f)
+\int (\phi'_\alpha(f)-\phi'_\alpha(\bar f))\,d(N-nP)+\lambda W_\alpha.
$$
It is at least $bB-O_P(L)$ for some $b>0$, whereas $\lfloor L\rfloor$
equal bins give $O_P(L)$. Hence $B=O_P(L)$, and
$nD_\gamma(f,g)\asymp B+\sum \bar f_I Z_I^2$ by orthogonality.
The count oracle can use the best fit at the same count as that
comparator. The lower bound holds for every partition. This proof
does not rely on existence of a limiting risk constant.

## 2. A Brownian formula with a checkable condition for an exact constant

Scale horizontal distance by $w$ so the minimum length is exactly one.
On an interval $I$ of this scale with length $l$ and midpoint $z$, set
$$
B_I(\theta)=\theta^2 l^3/12,\quad N_I=W(I)^2/l,\quad
X_I(\theta)=\theta\int_I(t-z)\,dW(t).
$$
Here $W$ is standard Brownian motion and $W(I)$ its increment. Define
$$
H(\theta,\lambda,q)=\lim_{R\to\infty}\frac1R\mathbb E
\inf_{\pi}\sum_{I\in\pi}
[(1+q)B_I(\theta)-(1-q)N_I+2X_I(\theta)+\lambda],
\quad |q|<1/2,
$$
over all partitions of $[0,R]$ with lengths at least one.
The perturbation $q$ charges **true loss** while the base objective
selects the cuts. In particular the derivative of the minimum with
respect to the bin price would give count, not loss.

**Local lemma.** The limit exists, also in probability without the
expectation. It is concave in $(\lambda,q)$ and even in $\theta$.
For $\theta=0$ the true loss per length at zero price tends to
$-H(0,0,0)$ because the two objectives are exact negatives.
For $\theta\ne0$ changing horizontal units by $|\theta|^{-2/3}$
reduces to unit slope with minimum width $|\theta|^{2/3}$ and
multiplies cost per length by $|\theta|^{2/3}$.

*Argument.* Concatenation gives stationary subadditivity. For a
dyadic cell of length $l\ge1$ the Brownian oscillation on its triple
cell divided by $\sqrt l$ has bounded moments of every fixed order.
Thus for every partition $\sum N_I\le C Y_R$ and
$|\sum X_I|\le C\sqrt{Y_R\sum B_I}$ where $Y_R$ sums squared
normalised oscillations over the cells, $\|Y_R\|_2=O(R)$.
This gives an integrable linear lower bound. Equal bins of length
in $[1,2]$ give an upper bound with second moment $O(R^2)$ on compact
parameter sets. Apply the subadditive ergodic theorem on the integers.
Sandwich a real length by integers leaving pieces of lengths in $[1,2]$
on either side, using concatenation both ways. The extra costs are
tight. Concavity follows by taking infima of affine functions, and
reflection of the noise gives evenness. For later use convergence
of mean costs is uniform on compact parameter sets: near-optimal
$\sum B_I=O_{L^1}(R)$ by coercivity, giving uniform Lipschitz bounds
in $q,\lambda$ and locally in $\theta$ off zero. At zero the expected
minimum at any slope is at least the zero-slope value minus a term
vanishing per length as $\theta\to0$: on lengths below $J$ the cross
term costs $O(|\theta|JR)$ in expectation by Cauchy–Schwarz, and
on longer lengths absorb it into the bias with remainder $O(R/J)$
by the dyadic bound. For the reverse inequality tile by a fixed large
block and take $\theta\to0$ before increasing that block.

**Proposed sample limit.** Let $n^{1/3}w\to c>0$, and define
$$
\theta(x)=c^{3/2} f'(x)/\sqrt{f(x)},\qquad
F(t)=\int_0^1 f^\alpha H(\theta(x),\lambda,t f^{\gamma-\alpha})\,dx .
$$
For sufficiently small $|t|$, the minimum baseline-subtracted cost
plus $t nD_\gamma(f,g)$, divided by $L$, tends in probability to $F(t)$.
Consequently, with probability tending to one up to any fixed tolerance,
$$
\frac{F'_+(0)}{c}\ \le\ n^{2/3}D_\gamma(f,g)\ \le\ \frac{F'_-(0)}{c}.
$$
This follows by taking the two secant slopes at zero and then sending
the displacement to zero. At differentiability the bounds coincide.
In particular **the fitting power cancels** wherever the local derivative
exists almost everywhere, leaving
$c^{-1}\int f^\gamma H_q(\theta(x),\lambda,0)\,dx$.
The [follow-up proof draft](fixed-width-constant.md) addresses that
specific derivative using common cuts for a family of perturbed fits.
Concavity alone would give only almost-everywhere differentiability.

### A route to the sample limit

Here are the uniformity details behind the proposed formula. They
matter because optimising after a weak limit for a single fixed
partition would be unjustified.

1. **Force block boundaries.** Split each smooth piece into equal blocks
   of rescaled length between $J=(\log n)^6$ and $2J$ (round the number
   down). For small fixed tilt, the rate proof still bounds $B$ by
   $O_P(L)$ at a near minimiser. Clip the crossing bins at boundaries.
   In each block, if an end fragment has length below one, attach as
   much of the next interval as needed to reach one, taking it all if
   its remainder would be below one. Repairs at opposite ends are
   disjoint because the blocks are long. This changes $O(L/J)$ original
   and resulting bins. Splitting decreases the deterministic bias for
   the convex generator $\phi_\alpha+t\phi_\gamma$ on the density
   range by Jensen. Regrouping fragments of bounded rescaled length
   adds $O(1)$ per repair by Lipschitz continuity. The tilted loss
   can uniformly be expanded as deterministic bias plus weighted
   squared noise with $o_P(L)$ error on $B=O_P(L)$: the oscillation
   of $f$ on every bin tends to zero and the empirical height errors
   vanish uniformly. Freezing the curvature at the bin mean removes
   the mixed term. Each changed admissible bin costs $O_P(\log n)$
   in noise uniformly. The change in the centred integral is
   $O_P(\sqrt{L(L/J)}\log n+(L/J)\log n)=o_P(L)$ using the
   per-bin layer-cake bound on both partitions. This proves that
   forcing the boundaries costs $o_P(L)$. Only deterministic bias
   is evaluated on inadmissible intermediate fragments.
2. **Couple the counts.** Use the classical Komlós–Major–Tusnády
   empirical CDF approximation after the probability integral
   transform. In count units the centred cumulative counts are
   $\sqrt n$ times a Brownian bridge at $P([0,x])$, with uniform
   error $O_P(\log n)$. Add the independent endpoint normal to
   represent the bridge by a motion minus its linear correction.
   On a block the latter costs $O_P(\sqrt n Jw)$ in count units.
   Represent the motion in physical coordinates as
   $\int\sqrt f\,dW$. Freeze $\sqrt f$ at the left endpoint $x_b$
   of each block. The maximum cumulative freezing error over blocks
   measured from their left ends is
   $O_P(\sqrt n(Jw)^{3/2}\sqrt{\log n})$ by the Gaussian maximal
   bound. Divide all three errors by $\sqrt{nw}$ to get an error
   smaller than every inverse power of $\log n$. The rescaled
   Brownian motions on disjoint blocks are independent.
3. **Freeze the slope.** In coordinates $x=x_b+wt$ use the linear
   approximation with slope $f'(x_b)$, retaining $\sqrt{nw^3}$
   in $\theta_b=\sqrt{nw^3} f'(x_b)/\sqrt{f(x_b)}$. The local
   deterministic bias, squared noise and centred term become
   $f(x_b)^\alpha$ times $B_I,N_I,2X_I$ respectively, with signs
   as in $H$. The extra loss uses power $\gamma$ and adds $B_I+N_I$.
   Indeed in the centred term the integrand is, to first order,
   $2 f(x_b)^{\alpha-1} f'(x_b)w(t-z)$. The remainder in both
   supremum and total variation is $O((Jw)^{1+\min(1,\eta)})$
   by the derivative modulus. Integration by parts transfers the
   cumulative coupling bound to these integrals. Uniform binwise
   errors are $o_P(1)$ since lengths are at most $2J$ in local
   units, Gaussian oscillations are $O_P(\sqrt{J\log n})$ uniformly,
   and the powers of $w$ dominate polylogarithms. The penalty
   replacement by $\lambda f(x_b)^\alpha$ per bin costs $o_P(L)$
   including the bounded total subtraction in $W_\alpha$.
4. **Average.** There are at most $L$ bins. Thus these uniform errors
   allow minimisation block by block. The variance of the independent
   Brownian minima divided by $L^2$ is $O(J/L)$ by the local lemma.
   Uniform convergence of the means and Riemann sums give $F(t)$.
   No rate of convergence of $n^{1/3}w$ is needed.

### Which count oracle?

For a prescribed **ordinary** count add $p m$ to the original score
cost, with $p$ of either sign. Its limiting minimum per $L$ is given
by replacing $\lambda$ by $\lambda+p/f^\alpha$ in $F(t)$. At a
target $m/L\to z$ the supremum over $p$ of this modified minimum
minus $pz$ is a lower bound on the limiting constrained cost. Equality
requires a recovery argument at fixed count. Even with equality,
taking the tilt derivative to obtain true loss needs another check.
Optimising the weighted price does not itself solve that oracle.
The rate proof above covers the oracle without either assumption.
For unpenalised least squares and a strictly positive nonconstant
$C^1$ density, see the [full count curve and perfect CIC](count-optimism.md#6-perfect-cic-over-all-feasible-counts).
That paper argument uses both signs of the ordinary price, reserves
blocks across the interval and treats the maximum count separately.
The other fitting powers and price weights here are outside that result.

## 3. Numerical check in the unit-slope experiment

[Program](../sim/fixed_width/local.cpp) and
[summary script](../sim/fixed_width/summary.py), with
[all results](../sim/fixed_width/summary.csv). Here $\delta$ denotes
the **local** floor $c(|f'|^2/f)^{1/3}$ on slopes. The program takes
$\theta=1$ with minimum length $\delta$, not a globally constant
density-sample width. It minimises the fitted cost exactly on a grid
and reports the actual integrated squared error per length. The common
term $2\int x\,dW$ cancels between partitions. Compile and run from
the simulation directory:

```sh
g++ -O3 -std=c++17 local.cpp -o /tmp/fixed
/tmp/fixed | python3 summary.py > summary.csv
```

48 independent paths shared across prices, resolutions and floors.
Length 64, spacing 1/32. Prices tested were 0, 2, 4, 6, 8, 10 and 14.

| Local floor | Loss at 0 | Loss at 2 | Lowest observed mean | Price giving it |
|---:|---:|---:|---:|---:|
| 0.25 | 7.236 | 5.459 | 1.906 | 8 |
| 0.50 | 3.943 | 3.117 | 1.766 | 6 |
| 1.00 | 2.024 | 1.698 | 1.478 | 4 |
| 1.50 | 1.228 | 1.185 | 1.185 | 2 |
| 2.00 | 1.061 | 1.169 | 1.061 | 0 |
| 3.00 | 1.453 | 1.528 | 1.453 | 0 |

At floor 0.25 price 8 changes the mean from price zero by
$-5.330\pm0.058$ (paired standard error). At floor 2 price 2
increases the loss. At floor 1 the means at price 4 were 1.389,
1.441 and 1.478 as the mesh halved from 1/8 to 1/32. Resolution
matters: these are finite-grid comparisons, not continuum estimates
with only Monte Carlo uncertainty. Selecting the best tested price
also gives optimistic comparisons. As a reference the unrestricted
optimal deterministic equal-bin loss per length is
$\min_l(l^2/12+1/l)=0.82548\ldots$. None of the tested means at
the finest resolution and length 64 beat it. No uniform ordering
over floors or prices follows from this experiment.
