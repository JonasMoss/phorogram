# How much can choosing the number of bins repair?

See [AIC after fitting the cuts](count-optimism.md) for the cube-root correction and open questions about expected risk.

See [the joint theorem for squared error and KL](unified-fit-loss.md) for the four fit and evaluation combinations and the matched-loss identity.

Draft for [issue 12](https://github.com/JonasMoss/phorogram/issues/12).
These are proposed results with proof arguments for review, independently
unverified. The sample arguments below are new. The two starting points are
[least squares at fixed count](https://github.com/JonasMoss/phorogram/blob/65f49b56d43bfd26cff3d28d2bca3ea0179f229c/oracle/notes/least-squares-count.md)
and [price per bin](https://github.com/JonasMoss/phorogram/blob/65f49b56d43bfd26cff3d28d2bca3ea0179f229c/oracle/notes/price-per-bin.md).
All limits concern **realised integrated squared error in probability**.
Convergence of means would require tail control.

## 1. Two results in the local experiment

Observe $dS=x\,dx+dW$ on $[0,L]$ with standard Brownian motion. Allow every
partition with lengths at least $\delta$. Fit each bin by $S(I)/|I|$.
For each feasible integer $m$ maximise $Q=\sum S(I)^2/|I|$ at that count.
Write $R_m$ for the integral of the squared difference between that fit and
$x$. The oracle sees the truth only when selecting among these fits.
Put
$$
\Lambda=2\log(1/\delta),\quad d=L\Lambda^{-1/3},\quad
k=6^{-1/3},\quad \kappa=k/2,\quad T=L\Lambda^{2/3}.
$$
Take $L\to\infty$ first, then $\delta\downarrow0$. Convergence means that
for each positive tolerance the iterated upper limit of the failure
probability is zero. Use any measurable ties.

**A. Fixed counts and their oracle.** Uniformly for $m/d$ in compact
subintervals of $(0,\infty)$, the proposed full curve is
$$
R_m/T=H(m/d)+o_P(1),\qquad
H(z)=\begin{cases}
1/(12z^2)&0<z\le k,\\
\kappa+z-k& k\le z\le2k,\\
1/(3z^2)+z/2&z\ge2k.
\end{cases}
$$
Consequently $\min_m R_m/T\to\kappa$ and every count within $o_P(T)$
of that minimum satisfies $m/d\to k$. In particular the loss per unit
length is asymptotic to $(\log^2(1/\delta)/12)^{1/3}$.

**B. Penalised fit.** Maximise $Q-\lambda m$ and suppose
$\lambda/\Lambda\to\rho\ge0$, with nonnegative prices. Write $z=m/d$
and divide loss by the oracle loss. The entries are probability limits
except for the row of bounds.

| Price ratio | $z$ | Relative loss |
|---|---|---|
| $\rho>1$ | $k\rho^{-1/3}$ | $\rho^{2/3}$ |
| $\rho=1$ | $[k,2k]$ | $1+(z-k)/\kappa+o_P(1)$ |
| $1/2<\rho<1$, $t=2\rho-1$ | $2kt^{-1/3}$ | $t^{2/3}+2t^{-1/3}$ |
| $0\le\rho\le1/2$ | $+\infty$ | $+\infty$ |

An interval means distance to it tends to zero. The one-sided limits
at 1 are 3 and 1. No unique value at 1 follows from a first-order price.

**Derivation using the linked lemmas.** In their notation write $u$ for
the number of long bins divided by $d$. For bounded $z$ and bounded
normalised bias, the cross term is negligible. The run bound in Lemma 4
of the price note gives $N/T\le\min(z-u,z/2)+o_P(1)$ since the number
of odd runs is at most the number of long bins plus one. Jensen gives
$B/T\ge1/(12u^2)-o(1)$. Thus minimise
$$
1/(12u^2)-\min(z-u,z/2),\qquad 0<u\le z .
$$
The unique minimiser is $u=\min(z,\max(k,z/2))$. Equal long bins with
one extreme short bin at each of a chosen subset of their cuts attain
both bounds by Lemma 3, allowing one rounding error. Hence true loss
adds back twice the noise, giving A. For uniformity use a finite mesh of
counts, refine the lower neighbour to the desired count (fit improves),
then use continuity and strict separation of the minimum on compact sets.
The cross-term bound absorbs unbounded bias. Counts tending to zero in
these units are excluded by Jensen. For arbitrarily large counts refine
the construction at a large fixed $z$ up to $L/(2\delta)$, then use the
equal-bin comparison at the end of the count note. For B add $\rho z$
to the **fit** objective. The run bound gives coercivity for $\rho>1/2$.
At or below half, arbitrarily large fixed $z$ beat every bounded range.
This also shows why minimising the true curve plus a price would give
a different answer.

## 2. Samples on a known compact interval

Let $X_1,\ldots,X_n$ be iid from a continuous density $f$ on $[0,1]$,
bounded away from zero. Use a fixed finite subdivision on each piece of
which $f$ is constant or $C^1$ up to the ends with $0<c\le|f'|\le C$.
Assume at least one sloping piece. The estimator need not know the pieces.

Allow all real cuts with minimum width $w=n^{-\beta}$, **fixed**
$1/3<\beta<1$. Write $p_I=\int_I f$, $\hat p_I=N_I/n$ and fit
$\hat f_I=\hat p_I/|I|$. Use left-closed bins, including 1 in the last.
For each feasible $m$ maximise either score below to within 1 in total
score, with a measurable choice. This tolerance avoids attainment issues.
$$
Q_{LS}=n\sum_I\hat p_I^2/|I|,\qquad
Q_{ML}=2\sum_I N_I\log(\hat p_I/|I|).
$$
Use $0\log0=0$. In both cases evaluate $R=\int(\hat f-f)^2$.
Define
$$
\Lambda=2\log(n^{-1/3}/w),\quad h=(\Lambda/n)^{1/3},
\quad d=1/h,\quad T=nh^2=d\Lambda,\quad
a=f'^2/12,\quad J=\int(f|f'|)^{2/3}.
$$

### A. Oracle selection after fitting at every count

**Least squares.** The following one-dimensional optimisation gives a
candidate sharp constant even when noise varies with position. Set
$F=\max f$. For $p>F/2$ put
$$
t_p=p-(f-p)_+,\qquad u_p=(2a/t_p)^{1/3},\qquad
G(p)=\int_0^1 [a/u_p^2+f u_p\,\mathbf1_{f>p}]\,dx .
$$
Use zero for the first term on flats. Then the proposed limit is
$$
h^{-2}\min_m R_{LS,m}\ \longrightarrow\ \inf_{p>F/2}G(p).
$$
Here $p$ is a scalar price in units of $\Lambda$. The minimisation
includes the limiting value at $F/2$ by taking the infimum. In particular
$p=F$ gives $\kappa F^{2/3}\int |f'|^{2/3}$. Lowering the price shortens
bins throughout the low-density region but buys noise bins near the peaks.
A pointwise choice $p=f(x)$ would miss this tradeoff.

**Likelihood.** With the same outer oracle and the same squared error,
the corresponding proposed limit is
$$
h^{-2}\min_m R_{ML,m}\ \longrightarrow\ \kappa J.
$$
Equivalently the multiplier of $(\log n/n)^{2/3}J$ is
$[12(\beta-1/3)]^{2/3}/12$. Its limit as $\beta\uparrow1$ is $1/3$.
The order of limits matters.

### B. Penalised selection

Maximise $Q-P_n(m)$ to within 1. For $P_n(m)=p\Lambda m$ with fixed
$p>F/2$, LS has $R/h^2\to G(p)$ and
$m/d\to\int u_p(1+\mathbf1_{f>p})$. For ML with $P_n(m)=\rho\Lambda m$
the relative losses in B of Section 1 apply with denominator $\kappa Jh^2$.
Multiply that table's count column by $\int(f'^2/f)^{1/3}$.
At $\rho=1$ retain only the count interval and the relative loss interval
$[1,3]$. Where the extra bins go now matters for squared error.

**RMG penalty on this wider-bin family.** On the twice-log-likelihood scale take
$$
P_n(m)=2\left[\log {n-1\choose m-1}+(m-1)+(\log m)^{5/2}\right].
$$
Then the proposed ML limit is
$$
R/h^2\to\kappa J\rho_\beta^{2/3},\qquad
\rho_\beta=\frac{2/3}{\beta-1/3}>1.
$$
Thus $R/(\log n/n)^{2/3}\to J/3$ for each fixed interior $\beta$.
This uses the original penalty and a changed width restriction.

## 3. Argument for the sample statements

The following details are intended to make the proposed extension
checkable. In particular one cannot substitute a joint sequence for the
iterated limits of Section 1 without additional estimates.

### Uniform score approximations

Write $f_I=p_I/|I|$, $Z_I=(N_I-np_I)/\sqrt{np_I}$,
$B_I=n\int_I(f-f_I)^2$, and $B=\sum B_I$.
Exactly $nR=B+\sum f_I Z_I^2$. Subtract the score from a common baseline
($2\sum_i f(X_i)-n\int f^2$ for LS, $2\sum_i\log f(X_i)$ for ML).
The resulting costs are
$$
A_{LS}=B-\sum f_I Z_I^2+o_P(T+B),\qquad
A_{ML}=2n\sum\int_I f\log(f/f_I)
 -(1+o_P(1))\sum Z_I^2+o_P(T+B).
$$
Here and below uniform errors mean that a single random bound works
over all admissible partitions. The ML bias is comparable to $B$ by
Taylor's theorem. For $B=O(T)$ it equals $\sum B_I/f_I+o(T)$ since
the maximum oscillation on a bin tends to zero by Lipschitz continuity.

Here are details for the errors. With probability tending to one, every
interval $I$ satisfies
$$
|N_I-np_I|\le C(\sqrt{n|I|\log n}+\log n).
$$
Apply Bernstein on an $n^{-3}$ mesh and sandwich between grid intervals.
This gives uniform relative count error $o(1)$ for allowed bins and
justifies the likelihood expansion. The remaining centred integrals
are sums against $d(N-nP)$ of $f-f_I$ or $\log(f/f_I)$ up to a constant
factor. To see they are $o_P(T+B)$, call lengths below
$b=h/(\log n)^{10}$ short. Integration by parts and the interval bound
give total short contribution $O(\sqrt{nb\log n}+\log n)=o(T)$.
For a long bin within a sloping piece, $B_I\gtrsim n|I|^3$.
On a dyadic length scale $l\le |I|<2l$, group left endpoints in cells
of size $l$. The maximum centred count of any subinterval of a given
triple cell, divided by $\sqrt{nl}$, has tail at most $Ce^{-ct^2}$
for $1\le t\le C_0\sqrt{\log n}$. Condition on the cell count, apply
the empirical CDF inequality of Dvoretzky, Kiefer and Wolfowitz inside,
and use Bernstein for the count itself. There are $O(1/b)$ cells in
total and at most one such bin per cell. Hence the sum of squared
maxima above $K\log\log n$ (threshold on the square) is $o_P(d)$
for sufficiently large $K$, by truncation at $C_0^2\log n$ and Markov.
Integration by parts bounds each term by $C\sqrt{n|I|^3}$ times its
cell maximum. For lengths up to $h$ use $\sum |I|^{3/2}\le\sqrt h$
on the ordinary cells. For longer lengths use Cauchy–Schwarz and at
most $d$ bins. Exceptional cells contribute $o_P(\sqrt{Bd})$.
Flat pieces contribute zero. For the finitely many bins crossing
junctions, split at the junctions. On a monotone part use the layer
cake representation of the positive and negative parts of the
integrand. The interval bound and Cauchy–Schwarz give
$O(\sqrt{B_I}\log n+\log n)$ per piece: discard levels below $n^{-2}$
and use $\int\sqrt{|\{|g|>t\}|}\,dt\lesssim
\sqrt{\log n}\|g\|_2$ on the remaining bounded range.
This completes the cross-term estimate.

### Counting noise opportunities

Long bins have $\sum Z_I^2=o_P(T+\Lambda m)$ by the triple-cell
estimate. Pair consecutive short bins in each run, leaving one single
if necessary. Uniformly over partitions,
$$
\sum_{\text{pairs or singles }D}
\left(\sum_{I\in D}Z_I^2-\Lambda\right)_+=o_P(T+\Lambda m).
\tag{1}
$$
This is the key step. Two touching bins have only one freely searchable
location at the finer scale. To verify (1), fix dyadic lengths $l_1,l_2$
between $w$ and $b$ (allow the last scale to overlap $b$).
Round the shared endpoint on a mesh $\min(l_1,l_2)/(\log n)^6$
and the two outer endpoints on their respective meshes $l_i/(\log n)^6$.
For singles round both ends on one mesh. There are at most
$w^{-1}(\log n)^C$ rounded configurations. By the interval bound
rounding changes each $Z$ by $o(1/\sqrt{\log n})$ uniformly.
Within a partition the rounded configurations of disjoint groups
are distinct. At a fixed configuration the vector of one or two
standardised counts has covariance bounded by the identity. Each
unit projection is a sum of independent centred variables bounded
individually by $C/\sqrt{nw}$. A $1/\log n$ net of the circle and
Bernstein give tail $(\log n)^C\exp[-(1-o(1))s/2]$ for squared norm
above $s\le C_0^2\log n$. Thus the total excess over
$(1+\epsilon)\Lambda$ is $o_P(T)$ for each fixed $\epsilon>0$,
since $w^{-1}e^{-\Lambda/2}=n^{1/3}$. For a quantitative version use the threshold
$\Lambda+C_1\log\log n$ instead: the exponent error is $O(1)$ on
this range. This proves the bound with **that threshold** for all
counts, and with $\Lambda$ for $m=O(d)$.

Conversely a window of length $h/\log n$ beside a prescribed cut
contains a disjoint list of $\lfloor h/(w\log n)\rfloor$ trials.
With high probability one has $Z_I^2\ge(1-\epsilon)\Lambda$.
Indeed, Poissonise with mean $n$. Stirling's formula summed over a
standardised width $1/\sqrt\Lambda$ above the positive threshold
gives probability at least
$c\Lambda^{-1/2}\exp[-(1-\epsilon)\Lambda/2-o(1)]$ per trial,
uniformly since $nw$ grows polynomially. Failure is exponentially
small in a power of $n$, so a union bound over polynomially many
prescribed windows survives conditioning on total count $n$.
Replacing a cut by both ends of a successful interval costs one bin.
Inside a long bin the same operation costs two. For any fixed number
of insertions per original bin use separate windows. All displaced
lengths are $o(h)$.

### The deterministic optimisation

Use $q=1$ for LS and $q=f$ for ML. Set $A=a/q$, $v=f/q$,
$V=\max v$. Units are $T$ for costs and $d$ for counts. At price
$p\ge V/2$ the limiting minimum penalised cost is
$$
D(p)=\int\min_{u\ge0}\{A/u^2+[p-(v-p)_+]u\}\,dx .
\tag{2}
$$
Read minimum as infimum at a zero coefficient. The density $u$ counts
long bins per unit length in units of $d$. For $p>V/2$ its optimal
value is $(2A/[p-(v-p)_+])^{1/3}$.

For precision, first restrict to $m=O(d)$ and $B=O(T)$.
Subdivide into a fixed fine mesh respecting the smooth pieces.
Ignore bins crossing mesh boundaries in the noise bound (each costs
$O_P(\log n)$ uniformly), retaining their nonnegative bias.
In a cell of length $l$ with $k'$ long bins and $s'$ short bins,
there are at most $\min(s',(s'+k'+1)/2)$ groups in (1).
With $u=k'/(dl)$ and $y=s'/(dl)$, the lower bound per length is
$$
A/u^2+p(u+y)-v\min(y,(u+y)/2).
\tag{3}
$$
Use lower cell bounds on $A$ (minimum absolute derivative squared
divided by $12\max q$) and upper ones on $v$. Indeed, short lengths
total $O(db)=o(1)$ and on sloping pieces each crossing bin covers
$o(1)$ length there by the bias bound. Jensen on the remaining
length gives the first term, using the double-integral formula for
variance. Minimising over $y$ gives zero extra bins for $p>v$, one
per long bin for $p<v<2p$, and any fraction between for $p=v$.
At $v=2p$ additional pairs cost zero to first order. Taking the mesh
to zero yields (2) as a lower bound. For $p>V/2$ the same bound
controls all counts since (1) gives a net positive multiple of
$\Lambda m$ up to $o_P(T+\Lambda m)$, and the bias controls $B$.

For the matching construction approximate $u$ by bounded positive
step functions, use equally spaced long bins within each cell and
insert the prescribed singles at cuts. For $y>u$ use additional
interior insertions at two bins apiece. Integer errors per cell are
bounded. This attains (3) by the window bound and Taylor expansion,
then mesh refinement. A flat cell needing no long bins can use one.
For $p>V/2$ equality forces the indicated long-bin densities and
biases and saturation of the noise bound. More explicitly the
nonnegative gaps in (3) sum to $o_P(1)$ after mesh refinement.
For the long density the gap from the tangent minimum is
$t(u-u_*)^2(2u+u_*)/(2u^2)$ with $t=p-(v-p)_+$ and optimum $u_*$.
Thus Cauchy–Schwarz gives convergence in integrated absolute difference
when $t$ is bounded below. On flats use the linear gap $tu$.
The short count gap controls distance to the minimising choices away
from $p=v$ and $2p=v$. Near $p=v$ excess over $u$ is still controlled.
These facts permit multiplication of the bias and noise sums by
continuous weights, in particular by $f$ to recover ML squared error.

### Passing from price to a prescribed count

For $z=m/d$ in a compact subset of $(0,\infty)$ the limiting
unpenalised cost divided by $T$ is
$$
C(z)=\sup_{p\ge V/2}\{D(p)-pz\}.
$$
The lower bound is immediate. Here is why equality holds even when
the supporting price is not unique as a function of count.

* For LS the optimal count $z(p)=\int u_p(1+\mathbf1_{f>p})$
  decreases continuously from a finite $z_0$ at $F/2$ to zero.
  On sloping pieces every level set has measure zero, and at a peak
  the singularity in $u_{F/2}$ is integrable by change of variable
  to $f$. Set $u_{F/2}=0$ on flat maxima. For $z<z_0$ use the
  construction at the corresponding price. For $z\ge z_0$ take
  $p\downarrow F/2$ and spend the excess count in pairs in an
  arbitrarily small fixed neighbourhood of a maximum. Each pair
  gains arbitrarily close to $F$ in units of $\Lambda$. Use a
  positive step density there before taking limits. The bias stays
  at its endpoint value.
* For ML the counts sweep from infinity to zero, with the interval
  at 1 filled by adding a fraction of singles at existing cuts.
  The construction gives equality throughout.

To enforce an exact count, approach from slightly smaller counts
and refine. Splitting never decreases either score and any partition
can be refined up to $1/(2w)$ bins, rounded down, by summing
$\lfloor |I|/w\rfloor$. Continuity of $C$ and a finite mesh in $z$
make this uniform. All comparison constructions can be chosen from
finite deterministic lists of windows for each fixed tolerance.

For LS the limiting true loss divided by $h^2$ is twice the limiting
bias minus $C(z)$. At $z\ge z_0$ the bias is still uniquely determined:
apply (3) at $F/2$ off the set $f>F-\epsilon$, where the tangent
gap controls $u$. On the remaining set the bias is bounded by the
total gap plus the integral there of the minimum in (2), which tends
to zero. Consequently the loss beyond $z_0$ is
$G(F/2+)+(F/2)(z-z_0)$. Below it the loss is $G(p)$.
For ML away from price 1, substitution in (3) gives the two finite
rows of the price table after weighting by $f$. At 1 the bias alone
is $\kappa J$, and the extra noise is between zero and
$\int f(2a/f)^{1/3}=2\kappa J$. The lower endpoint is attained
at the smallest count in the interval. These arguments hold along
every convergent sequence of normalised counts on the simultaneous
bounds above, including random counts by subsequence compactness.

For completeness, $z\to0$ forces diverging normalised bias by Jensen
on any sloping subinterval. For $z\to\infty$ refine a construction
at arbitrarily large fixed count ratio, where $C(z)\to-\infty$,
up to $1/(2w)$. Beyond this compare to equal bins at each count.
Uniformly their $\sum Z_I^2\gtrsim m$ with high probability:
under Poissonisation each bin independently has probability bounded
below of $|Z_I|>1/2$, so exponential concentration survives conditioning
and a union bound. Their bias is $O(nw^2)=o(T)$. A cost tending to
minus infinity in units of $T$ forces diverging normalised true loss
by the score expansions. This excludes both tails for either oracle.
For ML at prices at or below half, the penalised limiting cost at
large fixed $z$ tends to zero or minus infinity respectively, strictly
below the minimum on every compact count range. This proves the
divergence assertions.

### Why the nonlinear penalty localises

Stirling gives $P_n(m)/T=\rho_\beta m/d+o(1)$ on compact count
ranges. For large counts that approximation alone would be insufficient.
Round all endpoints on a common mesh $w/(\log n)^6$. The earlier
rounding argument costs $o(m)$ in squared counts. There are at most
$\binom{M}{m-1}$ configurations, $M=\lceil w^{-1}(\log n)^6\rceil$.
For a fixed rounded partition under Poissonisation, truncate each
$Z_I^2$ at $C_0^2\log n$. Its exponential moment at $(1-\epsilon)/2$
is bounded by a constant depending only on $\epsilon$, by the Poisson
Bernstein bound and $nw\gg(\log n)^3$. Independence, the union bound
and conditioning therefore give simultaneously
$$
(1-\epsilon)\sum Z_I^2
\le 2m\log(eM/m)+O_\epsilon(m+\log n)
$$
with high probability. The interval bound removes truncation.
Since $\log(n/M)\sim(1-\beta)\log n$, choosing $\epsilon$ sufficiently
small leaves positive slack of order $m\log n$ against the penalty
for $m\ge d$. For $m=o(d)$ use (1) and diverging bias. Thus the
selected count is localised and the interior price formula applies.

## 4. The RMG penalty with an imposed width of 1/n is a separate question

For a precise sample target fix the same $f$, known support, cuts
at observations, $w=1/n$, and maximise $Q_{ML}-P_n$ over all feasible
partitions. Exclude the greedy shortlist and the separate regular
histogram option. Define $h_1=((4/3)\log n/n)^{1/3}$.

**Open question.** Does the pair
$$
\left(h_1\hat m,\ R/h_1^2\right)
\quad\longrightarrow\quad
\left(k\int(f'^2/f)^{1/3},\ \kappa J\right)
$$
in probability? The second coordinate would give $J/3$ on the
$(\log n/n)^{2/3}$ scale. This is the favourable-side prediction,
not a consequence of the critical row. Even a vanishing fraction
of very small bins could affect the second coordinate. For example
one bin of width $1/n$ with count $r\to\infty$ contributes order
$r^2$ to $nR$ but only order $r\log r$ in likelihood deviance.
The uniform quadratic approximation, moderate deviation estimate and
large-count penalty slack all need replacement here. The same warning
applies to importing the Brownian factor three at this endpoint.
