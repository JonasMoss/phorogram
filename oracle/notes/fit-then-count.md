# How much can choosing the number of bins repair?

**Paper.** [Section 5](#5-the-least-squares-count-curve-in-mean) gives
the least-squares count curve and hindsight risk in mean for small
minimum widths, including $1/n$. [Section 6](#6-sparse-counts-and-exceptional-clusters)
covers still smaller widths with $n^2w\to\infty$. These results give the
[threshold for perfect CIC](count-optimism.md#8-the-threshold-for-perfect-cic).

See [the joint theorem for squared error and KL](unified-fit-loss.md) for the four fit and evaluation combinations and the matched-loss identity.

Draft for [issue 12](https://github.com/JonasMoss/phorogram/issues/12).
Sections 1–4 are proposed results with proof arguments for review,
independently unverified. The two starting points are
[least squares at fixed count](https://github.com/JonasMoss/phorogram/blob/65f49b56d43bfd26cff3d28d2bca3ea0179f229c/oracle/notes/least-squares-count.md)
and [price per bin](https://github.com/JonasMoss/phorogram/blob/65f49b56d43bfd26cff3d28d2bca3ea0179f229c/oracle/notes/price-per-bin.md).
Sections 1–4 concern realised integrated squared error in probability.
Sections 5 and 6 include the tail bounds for least squares.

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

**Least squares (Paper).** The following one-dimensional optimisation
is the specialisation of section 5 to these widths and densities. Set
$F=\max f$. For $p>F/2$ put
$$
t_p=p-(f-p)_+,\qquad u_p=(2a/t_p)^{1/3},\qquad
G(p)=\int_0^1 [a/u_p^2+f u_p\,\mathbf1_{f>p}]\,dx .
$$
Use zero for the first term on flats. The limit in mean is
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

For forward KL with observation cuts and the linear density see
[attainment over all counts](likelihood-count.md#removing-the-count-cap)
(Computer-assisted, AI-refereed).
Its short-bin bound does not control squared error.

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

## 5. The least-squares count curve in mean

**Paper.** No human has read this proof. An independent AI agent refereed
it and found no gap ([report](../reviews/perfect-cic-referee.md)). This section supplies the sample estimates for [perfect CIC](count-optimism.md#7-perfect-cic-below-the-cube-root-width).
It uses ordinary bin counts. Charging a price proportional to each fitted
height would change the comparison.

Let $f>0$ be continuous and nonconstant on $[0,1]$, $C^1$ up to the ends
of each of finitely many pieces. Derivatives may vanish. Take the iid
least-squares experiment of section 2, including its one-unit total
score tolerance, at **every** feasible count $k$. Assume
$$
 \ell=\log(n^{-1/3}/w)\longrightarrow\infty,\qquad
 m=nw,\qquad \log^+(1/m)=o(\log n).
 \tag{4}
$$
Here $m$ denotes the expected count at density one in a shortest bin.
This includes $w=1/n$ and all the fast widths of
[Least width and price per bin](../entries/width-and-price.md).
For $y>0$ let $t_y>0$ solve
$$
 m y\,\psi(t_y/(my))=\ell,\qquad \psi(s)=(1+s)\log(1+s)-s .
$$
Use the following scale in place of the one in section 2,
$$
 \Lambda=t_1^2/m,\qquad h=(\Lambda/n)^{1/3},\qquad
 d=1/h,\qquad T=d\Lambda=nh^2 .
$$
Work along any subsequence with $m/\ell\to b\in[0,\infty]$. Let
$v(x)=\lim t_{f(x)}^2/t_1^2$, $V=\max v$, $a=f'^2/12$. The three
possibilities are

| Limit | Scale | Noise profile |
|---|---|---|
| $b=\infty$ | $\Lambda\sim2\ell$ | $v=f$ |
| $0<b<\infty$ | $\Lambda\sim\ell\,\tau_1^2/b$ | $v=\tau_f^2/\tau_1^2$, with $by\psi(\tau_y/(by))=1$ |
| $b=0$ | $\Lambda\sim\ell^2/[m\log^2(\ell/m)]$ | $v=1$ |

These follow by inversion, uniformly for $y$ in compact positive
intervals, using $\psi(s)\sim s^2/2$ at zero and $\psi(s)\sim s\log s$
at infinity. In particular $\Lambda\ge2\ell$, $\log\Lambda=o(\ell)$,
$t_1\to\infty$ and $d=n^{1/3+o(1)}$. In the last row use
$\ell=(2/3)\log n-\log m$ and $\log^+(1/m)=o(\ell)$.
The profile as a function of density is either strictly increasing
or constant.

### Statement and consequences

For $p\ge V/2$ define
$$
 t_p^*(x)=p-(v(x)-p)_+,\quad
 H(p)=\int_0^1\inf_{u>0}\{a/u^2+t_p^* u\}\,dx
     =3\int_0^1 a^{1/3}(t_p^*/2)^{2/3}\,dx .
$$
For $z>0$ let $p_z$ maximise $H(p)-pz$. Put
$$
 s(z)=H(p_z)-p_z z,\qquad r(z)=p_z z-H(p_z)/3 .
 \tag{5}
$$
Write $S_k=n[R_n(\hat g_k)-R_n(f)]$ in the
[least-squares convention](count-optimism.md#1-three-problems-with-different-targets)
and $D_k=n\int(\hat g_k-f)^2$. For every compact interval
$K\subset(0,\infty)$,
$$
 E\max_{k/d\in K}
   \{|S_k/T-s(k/d)|+|D_k/T-r(k/d)|\}\longrightarrow0 .
 \tag{6}
$$
An empty maximum here is zero. Both count tails escape. For every
$A>0$ there is such a $K$ with
$$
 \Pr\{\inf_{k/d\notin K} D_k/T>A\}\to1,\qquad
 \inf_{k/d\notin K} E D_k/T>A\quad\text{eventually}.
 \tag{7}
$$
Here and throughout, the indices are feasible integers. The hindsight
loss divided by $h^2$ converges in $L^1$ to $r_*=\min_{z>0} r(z)>0$,
and the best expected loss at a deterministic count has the same limit.

When $v=f$, this gives the scalar least-squares answer of section 2.
At $w=1/n$ the profile instead becomes constant. With
$J_0=\int |f'|^{2/3}$ and $k_0=6^{-1/3}$, substituting in (5) gives
$r(z)=J_0 H_0(z/J_0)$, where $H_0$ is the three-piece curve $H$
in section 1. In particular the unique minimum is at $z=k_0J_0$ with
$r_*=k_0J_0/2$. The scale here involves the square of an extreme
count, of order $(\log n/\log\log n)^2$. This calculation is specific
to least squares.

### Uniform control of the cross term

Write $U(I)=N_I-nP(I)$ for centred counts. For any partition set
$$
 B=n\sum_I\int_I(f-f_I)^2,\quad N=\sum_I U(I)^2/(n|I|),\quad
 X=\sum_I\int_I(f-f_I)\,dU .
$$
Exactly $S=B-N+2X$ and $D=B+N$. For $l=n^{-1/3}$ partition into
equal cells of widths between $l$ and $2l$. Let $R_j$ be the largest
absolute centred subinterval count on cell $j$ divided by $\sqrt{nl}$
and $Z=1+l\sum_j R_j^2$. Then $E Z=O(1)$ and simultaneously
$$
 |X|\le C(n^{1/3} Z+\sqrt{B n^{1/3} Z}).
 \tag{8}
$$
Indeed a cell of length at most $C_0 L$ has maximum centred
subinterval count bounded by
$C(\sqrt{nL x}+x)$ except with probability $C e^{-x}$ for $x\ge1$.
Condition on the cell count, use the empirical CDF inequality of
Dvoretzky, Kiefer and Wolfowitz, then Bernstein for the cell count.
This also covers left limits. Integrating the bound gives the moment
claim. Refine bins longer than $2l$ into pieces of length $[l,2l]$.
For each piece or original shorter bin, integration by parts bounds
its own cross term by its length times a constant times the sum of
the touched $\sqrt{nl}R_j$. Disjoint intervals of length at most $2l$
touching one cell have total length $O(l)$. On returning to the
original means the extra sum is bounded by Cauchy–Schwarz. The
weighted squared changes of means cost at most $B$, and the pieces
of length at least $l$ have total noise $O(n^{1/3} Z)$, since only
boundedly many meet each cell. This proves (8).

### Scanning a single bin or two touching bins

Call widths below $b_n=h/\ell^2$ short. The following bounds use
nonnegative error terms with expectation $o(T)$, simultaneously
over partitions with $k\le C_0d$ for any fixed $C_0$.

* Long bins have total noise $o_{L^1}(T)$. Group lengths in dyadic
  classes $[L,2L)$ from $b_n$ upwards, grouping left endpoints in
  cells of length $L$. Each class uses at most one bin per cell.
  There are $O(1/b_n)=O(d\ell^2)$ cells over all classes. In a
  triple cell use the preceding maximal bound. The expected sum
  of squared maxima in units $nL$ above $C\log\ell$ is $o(T)$
  by integration with $C$ large, since $n b_n=n^{2/3+o(1)}$.
  The retained contributions are $O(d\log\ell)=o(T)$.
* On a fixed spatial cell with density at most $y$, consider disjoint
  groups of one short bin or two adjacent short bins contained there.
  For any fixed $\epsilon>0$ their **total excess** above
  $(1+\epsilon)t_y^2/m$ per group is $o_{L^1}(T)$, even taking the
  supremum over the groups. Use the whole interval for a global
  version.

Here are details of the second assertion, important when $nw$ is
small. For fixed disjoint intervals with lengths $L_i\ge w$ the
vector with coordinates $U(I_i)/\sqrt{nL_i}$ has the following
one-sided projection bound in each unit direction,
$$
 \Pr\{\text{projection}\ge s\}
 \le \exp[-m y\,\psi(s/(\sqrt m\,y))].
 \tag{9}
$$
Indeed the uncentred contribution $Y$ per observation has absolute
value at most $1/\sqrt m$ and $n E Y^2\le y$. For $\lambda>0$ bound
$e^{\lambda Y}-1-\lambda Y$ by
$mY^2(e^{\lambda/\sqrt m}-1-\lambda/\sqrt m)$, take the logarithm
of the moment generating function after centring and optimise.
A fixed sufficiently fine net of directions controls the norm with
arbitrarily small relative loss. At $(1+\eta)t_y/\sqrt m$, the
exponent in (9) is at least $(1+\eta)\ell$ by convexity. At larger
arguments it grows at least linearly in their ratio to that threshold.

To pass to all real cuts choose dyadic length classes $[L_i,2L_i)$
starting at $w$. There are $O(\ell)$ classes. Group possible
endpoints into grid cells of length $\rho L_i$, $\rho=\ell^{-8}$,
using the smaller adjacent scale for the shared endpoint. Truncate
at the spatial cell ends. A box specifies the classes and one grid
cell per endpoint. There are at most $C\ell^C/w$ such boxes. Choose
the shared endpoint first and each outer endpoint has $O(1/\rho)$
choices of grid cell. The same count holds for singles. In a
disjoint collection a box can be used at most once, since the start
of its first interval varies by less than that interval's length.

At an endpoint with local scale $L$ use these rules.

1. If $nL>\ell^8$, round to the right grid edge. The change in
   centred count in units $\sqrt{nL}$ is bounded by a variable with
   tail bound $C(\sqrt{\rho x}+x/\sqrt{nL})$ except on probability
   $Ce^{-x}$ by the cell inequality above. Taking $x=A\ell$ makes
   the threshold $o(1)$ for any fixed $A$. By integrating from
   $A\ell$ upwards, the expectation of the squared error above
   that threshold is $O_A(e^{-A\ell})$.
2. If $nL\le\ell^8$, round to the first sample point in that cell
   at or to the right of the endpoint, or to the right grid edge
   if none. This preserves counts by the half-open convention.
   The change of centring in those units is $O(\rho\sqrt{nL})=o(1)$.
   Enumerate the grid edge and **every** sample point in the cell
   as candidates. Each such cell has expected count $O(1)$.
   For each tuple of distinct labels used, condition only on their
   positions. The other observations remain iid. The sum of the
   probabilities that the specified labels lie in their cells
   over the at most three labels and all choices is bounded by a
   constant, by independence and $n\rho L\le1$. The endpoint
   cells in each box are disjoint. The selected observations and
   their removed expectations cost $O(1/\sqrt m)=o(t_y/\sqrt m)$
   in norm.

Rounded lengths change by relative $O(\rho)$. Inequality (9) for the
remaining observations therefore applies with $m(1-C\rho)$ in place
of $m$. This loses only a factor $1-O(\rho)$ in the exponent at fixed
$s$, by monotonicity of $\psi$. Thus, after allowing the net and
rounding errors, the expected excess per box is bounded by
$$
 C_\epsilon (1+\Lambda)e^{-(1+c_\epsilon)\ell}+C_A e^{-A\ell}
$$
with $c_\epsilon>0$. More explicitly, use
$(a+b)^2\le(1+\eta)a^2+(1+1/\eta)b^2$ for the rounded norm and
the errors with $\eta$ small compared to $\epsilon$, then integrate
the linear exponent bound after reserving a fixed fraction of
$\epsilon$ for the tail. The box count times this bound is $o(T)$
since $1/w=d\Lambda^{1/3}e^\ell$. This proves the assertion. In
particular the noise of any bounded number of bins is $o_{L^1}(T)$
uniformly, by the single-bin bound with $y=\max f$ and the long-bin
bound. The proof uses one freely searchable location per **pair**,
even at the sparsest widths in (4).

### Buying a noise bin at a prescribed location

In any prescribed window of length $h/\ell$ consider disjoint trials
of width $w$. If $f\ge y>0$ there, the probability of finding a trial
with $U(I)\ge (1-\epsilon)t_y$ tends to one, uniformly in the window.
Indeed the mean $\mu$ of a trial is between $my$ and $m\max f$.
Its binomial upper tail is at least $\exp[-(1-\epsilon/2)\ell]$
eventually for $0<\epsilon<1$.

To see this, sum the mass function at consecutive integers from
$\lceil\mu+(1-\epsilon)t_y\rceil$ through a further
$\lfloor\sqrt\mu\rfloor$ integers. For $j$ in that range Stirling
gives mass at least
$$
 c j^{-1/2}\exp\{-\mu\psi((j-\mu)/\mu)-O((j-\mu)^2/n)\}.
$$
This follows by expanding the complementary term of the binomial
relative entropy, as $\mu,j=o(n)$. The error is $o(1)$ since
$t_y=O(\sqrt{m\ell}+\ell)$ and $w\ell\to0$. Uniformly
$1+\sqrt\mu=o(t_y)$. The rate at fixed excess decreases with $\mu$,
so convexity bounds it by $(1-3\epsilon/4)\ell$ eventually.
The sum of the prefactors is at least $\exp[-o(\ell)]$ since
$t_y/m=O(\sqrt{\ell/m}+\ell/m)$ and $\log^+(1/m)=o(\ell)$.

There are $\exp[\ell+o(\ell)]$ trials. The success indicators have
nonpositive pairwise covariances, since conditioning on a larger
count in one trial leaves fewer draws for another. Thus the failure
probability is at most the reciprocal expected number of successes.
Among $O(d)$ deterministic windows, the expected number of failures
is $o(d)$. Only this fraction matters. This avoids conditioning a
rare failure event on the total count when $\ell$ grows slowly.

### From spatial prices to all nearby counts

The function $H$ is continuous and strictly concave on $[V/2,\infty)$.
Indeed $t_p^*$ is increasing and concave in $p$, and $a>0$ on an
interval. Since $H(p)=O(p^{2/3})$ each maximiser $p_z$ in (5)
exists, is unique and varies continuously with $z>0$ by compactness
locally in $z$. In particular $s,r$ are continuous.

Here is a lower bound that also identifies the loss. Uniformly over
partitions with $k\le C_0d$ and $B\le C_0T$, for each fixed
$p\ge V/2$ and $q>0$,
$$
 \{S+(q^3-1)B\}/T + pk/d \ \ge\ qH(p)-o_P(1).
 \tag{10}
$$
By (8) the cross term is negligible. Subdivide into a fixed mesh
respecting the smooth pieces. On a cell of length $l$ let $u,y'$
be the numbers of contained long and short bins divided by $dl$.
Pair consecutive short bins in each run, with one single if odd.
There are at most $dl\min(y',(u+y')/2)+1$ groups. The scan bound
applies with the cell maximum density. Noise on the bounded number
of crossing bins is negligible. The total length of short bins is
$O(db_n)=o(1)$. In a cell with $\underline a=\min a>0$, each crossing
bin covers $o(1)$ length there, since a subinterval of length $s$
already contributes at least $n\underline a s^3$ in bias by the
pairwise variance identity. Jensen on the remaining length gives
at least $(1-o(1))l\underline a/u^2$ for $B/T$. Use zero when
$\underline a=0$. Dropping nonnegative crossing prices, we obtain
the cell lower bound per unit length, up to vanishing errors,
$$
 q^3\underline a/u^2 + p(u+y')-\overline v\min(y',(u+y')/2),
 \qquad \overline v=\max_{\rm cell} v .
$$
The scan tolerance contributes at most $O(C_0\epsilon)$ overall.
Minimising first in $y'\ge0$ gives the linear term
$[p-(\overline v-p)_+]u$ even at $2p=\overline v$. Minimising in
$u$ multiplies the unperturbed minimum by $q$. Send the tolerance
and mesh size to zero to prove (10).

For $k/d$ in a compact positive interval, equal-bin comparisons, (8)
and the scan bounds give a simultaneous bound on
$(B_k+N_k+|S_k|)/T$ by a constant plus a nonnegative error tending
to zero in mean. Indeed $B_{\rm equal}\le Cn/k^2$ by Lipschitz
continuity, the scan bounds give $N/T\le C+o_{L^1}(1)$ for all
these partitions, and $2|X|\le B/2+C n^{1/3}Z$. This proves
uniform integrability of the maximum and permits (10) on fitted
partitions with a sufficiently large $C_0$.

For the reverse bound at $q=1$, first take $p>V/2$. Use the profile
$$
 u=(2a/t_p^*)^{1/3},\qquad
 y'=0\ (v<p),\quad y'=u\ (v>p),\quad 0\le y'\le u\ (v=p).
$$
The attainable integrals $z=\int(u+y')$ form the interval between
the right and left derivatives of $H$ at $p$. Differentiate the
explicit integrand on each side, using $t_p^*$ bounded away from
zero locally. A constant fraction on the tie set fills the interval.
Thus every $z$ supported in the interior is covered. For
$p_z=V/2$ let $z_0=H'_+(V/2)\le z$. Take differentiability points
$p\downarrow V/2$, with corresponding counts increasing to $z_0$.
Spend the remaining count in pairs in an arbitrarily small fixed
neighbourhood of a maximum of $v$. Each pair can earn arbitrarily
close to $V$ in units of $\Lambda$, at price $2p$ tending to $V$.
This gives the limiting cost $H(V/2)-(V/2)z$. If the endpoint
derivative is infinite no finite count needs this construction.

In detail, for each fixed interior profile first bound $u$ below
by a small positive constant. This reduces the bias and changes the
total count by arbitrarily little. Use step averages on a sufficiently
fine fixed mesh for $u,y'$ and the additional pair density. The
integrated bias $\int a/u^2$ and noise integrals are approximated
arbitrarily well by bounded convergence as the mesh is refined and
the lower truncation removed, since $a/u^2$ at a positive optimum
is integrable and zero is used on flats. Within each cell place
$udl$ long equal bins up to rounding. At $y'dl$ of the interior
cuts use a neighbouring window of length $h/\ell$ and replace the
cut by the two ends of a width-$w$ trial. Lose at most a bounded
number of insertions to rounding per cell. For extra pairs use
interior windows within the long bins, cutting out one trial per
pair. With fixed profiles this requires only boundedly many separated
windows per bin. The separation can be a fixed multiple of $h$
since the step densities are fixed and $u$ is bounded below. Use
any trial on failure. The window bound with each cell's minimum
density gives the required noise from below up to arbitrarily small
error in probability. On displacing a long-bin endpoint by $o(h)$
the change of bias per bin is $o(nh^3)$ by Lipschitz continuity.
Additional interior splits only decrease bias. Taylor expansion on
the step mesh thus gives the desired upper bound on $B/T$.
Equation (8) removes the cross term. This construction attains the
required upper bound on training cost with arbitrarily small count
and value errors.

For exact counts target a slightly smaller $z$ first. Each bin
of length $L$ can be split into $\lfloor L/w\rfloor\ge L/(2w)$
pieces and all intermediate counts are possible. Refinement only
improves training cost. Since $1/(wd)\to\infty$, continuity and a
finite mesh of targets give the upper bound uniformly on compact
positive count ranges. A finite mesh of supporting prices in (10)
gives the lower bound there. In particular $S_k/T=s(k/d)+o_P(1)$
uniformly.

To identify $B_k/T$, test (10) at $p_{k/d}$ by the same finite
price mesh, for fixed $q$ above and below one. This gives
$$
 (q^3-1) B_k/T\ \ge\ (q-1)H(p_{k/d})-o_P(1).
$$
Divide with the appropriate sign and send $q$ to one. Hence the
bias is $H(p_{k/d})/3+o_P(1)$ in these units. In particular this
also works at the endpoint price, where the count can concentrate
near a density maximum. Use $D=2B-S+2X$ and uniform integrability
to conclude (6).

**Lean.** [SmallWidth.bias_limit and SmallWidth.curve](../lean/HistogramAIC/SmallWidth.lean)
prove the deterministic secant argument for convergent sequences.
Assuming the priced score tends to $H(p)$, (10) holds eventually to
every tolerance for each $q>0$, the normalised count tends to $z$
and the cross term vanishes, the limiting loss and optimism are
$pz-H(p)/3$ and $2pz-4H(p)/3$. The sample bounds giving these inputs
are on paper.

### Removing both count tails

**Paper.** On a fixed interval where $|f'|$ is bounded below, the
variance identity and Jensen give $B\ge c n/k^2$ for every partition.
This excludes small $k/d$. For large $k/d$, $s(z)\to-\infty$ since
$p_z\ge V/2>0$ and $p_z$ stays bounded for $z\ge1$. Refine the fit
at a large fixed multiple of $d$ to every larger count up to $1/(2w)$.
The training cost increases by at most one unit from the fit
tolerance. By (8),
$-S\le D+C n^{1/3}Z$ after absorbing $2|X|$ against $B$.
Thus all those losses exceed any prescribed multiple of $T$ with
probability tending to one, for a sufficiently large starting multiple.

Beyond $1/(2w)$ use equal bins at each count. Their bias is
$O(nw^2)=o(T)$ and their noise exceeds $c k$ simultaneously with
probability tending to one. Indeed under Poissonisation the cell
means $\mu_j$ are comparable to $m$. For $\mu_j\ge 1/2$ each
squared deviation exceeds $\mu_j/4$ with probability bounded below,
by the second and fourth centred moments and Paley–Zygmund. For
$\mu_j<1/2$ use a count of one, of probability at least $c\mu_j$
and squared deviation at least $1/4$. Thus in either case each cell
contributes at least $c/\min(1,m)$ with probability at least
$c\min(1,m)$, adjusting constants for the comparability. Chernoff's
bound for the independent trials costs $\exp[-c k\min(1,m)]$,
still negligible after conditioning on total count $n$ and summing
over $O(1/w)$ counts. Now $1/(wT)=e^\ell/\Lambda^{2/3}\to\infty$.
Apply (8) to the trial and the fit to finish the probability bound
in (7). Using twice the desired threshold gives the mean bound by
nonnegativity.

Finally $r(z)\ge c/z^2$ and $r(z)\to\infty$ at infinity by (5).
Take a deterministic count approaching a minimiser. Its loss gives
an integrable upper bound in the sense of uniform integrability by
(6). Equations (6) and (7) now give the claimed hindsight limit,
and sandwich the deterministic minimum of expected losses.

## 6. Sparse counts and exceptional clusters

**Paper.** Two AI referees independently reviewed this section at
6f737523. No human has read it. The setting is section 5 with a
different width assumption,
$$
 m=nw\le n^{-\eta}\quad\text{for some fixed }\eta>0,\qquad
 d=(nm)^{1/3}\to\infty,\qquad \Lambda=1/m,\quad T=d/m,\quad h=1/d .
 \tag{11}
$$
Thus $T=nh^2$. Use all real cuts, empirical heights and ordinary
least squares, within one unit in total training cost at every
feasible count. The density is continuous, strictly positive and
nonconstant, piecewise $C^1$ up to the ends of finitely many pieces.
We use $S,D,B,N,X$ from section 5, including its cross-term bound (8).

On every subsequence along which all the cluster scales $b_i$ below
have limits, the count curve converges uniformly in mean on each
compact positive count range as in (6), with both tails as in (7).
Along that subsequence the hindsight loss and the least expected
loss at a deterministic count have the same positive leading constant
in $h^2$ units. The constant can depend on the subsequence.
For selection with the exact optimism see
[the CIC threshold](count-optimism.md#8-the-threshold-for-perfect-cic).

### Which clusters matter?

Pass to a subsequence on which
$$
 b_i=n m^{i-1}/d
$$
has a limit in $[0,\infty]$ for each positive integer $i$. These are
the orders of the expected numbers of tight $i$-tuples in an interval
of length $h$. We have $b_2=d^2$, $b_{i+1}/b_i=m\to0$ and $b_i\to0$
for large fixed $i$. Let $s\ge2$ be the largest index with infinite
limit, $j=s+1$, $\lambda=\lim b_j<\infty$ and $A=s^2$.
Near an arbitrary intended cut one can find $s$ observations in
width $w$. They earn $A$ in units of $\Lambda$ for one extra bin.
Occasionally $j$ observations earn more. At $\lambda>0$ their
locations really matter.

For $w=c n^{-\beta}$ with $c>0$ and $1<\beta<2$, put
$$
 R=\frac43+\frac{2}{3(\beta-1)}.
$$
Indeed $d^3=nm$ gives, for $i\ge2$,
$$
 b_i^3=n^2m^{3i-4}
      =c^{3i-4} n^{2-(\beta-1)(3i-4)} .
$$
Thus $s=\lceil R\rceil-1$. The exceptional cases are precisely
$R=j$ an integer, or $\beta=1+2/(3j-4)$ for $j=3,4,\ldots$.
There $\lambda=c^{j-4/3}$. Otherwise $\lambda=0$.
At equality $b_{j-1}=b_j/m\to\infty$ and $b_{j+t}=b_j m^t\to0$
for every fixed positive integer $t$. Thus equality leaves both a
dense supply of ordinary cuts and a finite intensity of exceptional
cuts in each rescaled block.

When $\lambda=0$, write $J_0=\int |f'|^{2/3}$,
$k_0=6^{-1/3}$ and let $H_0$ be the three-piece curve in section 1.
The limiting loss at $k/d\to z>0$, its unique optimal count density,
and its minimum in $h^2$ units are
$$
 r(z)=A^{2/3}J_0 H_0(A^{1/3}z/J_0),\qquad
 z_*=k_0 J_0 A^{-1/3},\qquad r_*=\tfrac12 k_0 J_0 A^{2/3}.
 \tag{12}
$$
For example, $7/5<\beta<2$ gives $s=2$ and $A=4$. To see why the
subsequence matters, take $f(x)=1/2+x$ and alternate $w=n^{-3/2}$
and $w=n^{-4/3}$. Both satisfy (11) with $\eta=1/3$. The two values
of $A$ are $4$ and $9$, so (12) gives two different normalised minima.
The ratio in the [CIC threshold](count-optimism.md#8-the-threshold-for-perfect-cic)
still tends to one along the full sequence.

**Lean.** [Clusters.exceptional_levels](../lean/HistogramAIC/ClusterScale.lean)
gives the limits of $b_i$ for every $i\ge2$ at each exceptional power
$j\ge3$. The same file treats both sides of each transition.

### The local optimisation

**Paper.** Rescale the interval to $[0,d]$. Freeze position $x$ and use
$a=f'(x)^2/12$. A local interval of rescaled length $t$ has
approximation cost $at^3$ in $\Lambda$ units to first order.
On the rescaled line place a Poisson process with intensity
$$
 \lambda f(x)^j\,dy\,du_2\cdots du_j,\qquad
 0<u_2<\cdots<u_j<j^2/A .
$$
The location is $y$. The $u_i$ are offsets from the leftmost point
in units of $w$ in the original coordinates. The reward at this mark
is $g=j^2/\max(1,u_j)$. When $\lambda=0$ use an empty process.
Integrating the ordered offsets gives total intensity per unit length
$\lambda f(x)^j(j^2/A)^{j-1}/(j-1)!$. The part with $u_j\le1$ gives
an atom at reward $j^2$ of intensity $\lambda f(x)^j/(j-1)!$.
For instance at $\beta=7/5$, $j=3$, these intensities are
$81\lambda f(x)^3/32$ and $\lambda f(x)^3/2$.

Fix a count price $p>A/2$ and bias tilt $|q|\le1/2$. Write
$$
 \tau=\min(p,2p-A)>0,\qquad \Delta(g)=(g-\max(p,A))_+ .
$$
On a length-$M$ block take the minimum $V_M$ over arbitrary finite
partitions into positive lengths $t_i$ of
$$
 \sum_i\{(1+q)a t_i^3+\tau\}
       -\sum_{\text{internal cuts at marks}}\Delta(g).
 \tag{13}
$$
An ordinary cut costs $p$, or $2p-A$ if it carries a short bin.
At a mark one can also pay $2p-g$. Their minimum is
$\tau-\Delta(g)$. The final interval is charged $\tau$ even though
the right endpoint cannot carry a short bin. This harmless convention
costs at most $p-\tau$ per block when implemented.

For any subset of marks chosen for a discount, optimise each intervening
stretch of length $t$ by minimising
$(1+q)at^3/l^2+\tau l$ over integers $l\ge1$, using equal intervals.
This finite subset search gives (13). Any accidentally acquired
discount only lowers a trial cost, and every partition is bounded
below by the trial using its own marked cuts. On compact price ranges
in $(A/2,\infty)$, every optimal interval count and total tilted bias
are bounded by $C(M+1+\#\text{marks})$. Use the equal-unit trial with
a bounded end adjustment and the lower bound $\tau\sum_i1-\sum\Delta$.
Bounds on values and on differences when $p,q$ vary follow by the
same comparison.

Write
$$
 H(p,q)=\int_0^1\lim_{M\to\infty}\frac{E V_M(x;p,q)}{M}\,dx .
$$
The limit exists. Concatenation is allowed, and forcing a fixed
boundary into a longer optimum costs at most $\tau$, since splitting
reduces bias and the prescribed point is almost surely unmarked.
Thus a long interval tiled by $M$-blocks has mean cost per length
within $\tau/M$ of $E V_M/M$ in the limit. The bounded remainder
is negligible. This also proves measurability and allows integration
by the preceding first moment bound. The function is concave in
$(p,q)$, since the cost with cut types specified is affine, and is
locally Lipschitz.

Choose any maximiser $p_z>A/2$ of $H(p,0)-pz$ and put
$$
 s_0(z)=H(p_z,0)-p_z z,\qquad
 r(z)=2\,\partial_q H(p_z,0)-s_0(z).
 \tag{14}
$$
These are the training and loss curves used in (6). To see existence
of a supporting price, at large $p$ all discounts vanish, giving
$H(p,0)=3\int a^{1/3}(p/2)^{2/3}$. Near $A/2$ the discounts are
independent of $p$. Let $G$ be their mean per length integrated over
$x$. Then
$$
 3\int a^{1/3}(\tau/2)^{2/3}
 \le H(p,0)+G
 \le 3\int a^{1/3}(\tau/2)^{2/3}+C\tau .
$$
Indeed compare with the unmarked minimum, computed by allowing a
real interval density and rounding the count on a long block. For
the upper bound insert every mark into that trial. The right slope
at $A/2$ is infinite since $f$ is nonconstant. Thus a maximiser exists
in the interior, uniformly away from both ends over compact positive
$z$. This proves continuity of $s_0$. The derivative and independence
of the supporting price are justified below. For $\lambda=0$ use
$H(p,q)=3(1+q)^{1/3}\int a^{1/3}(\tau/2)^{2/3}$. Substitution on
$p>A$, $p=A$ and $p<A$ gives (12), including the interval of counts
supported by the kink at $A$.

### Why the bias derivative exists

Fix $x,p$. If $a=0$ the value is independent of $q$. Without positive
discounts use the unmarked formula. Otherwise let $\delta>0$ have
positive intensity of discounts at least $\delta$. A mark with this
discount and sufficiently much empty space on **both** sides must
be used in every optimum, simultaneously for $|q|\le1/2$.

Indeed, on an unmarked stretch the real optimal count is
$u=(2(1+q)a/\tau)^{1/3}t$ and its cost is $3\tau u/2$. Rounding
up adds at most $3\tau/(2u)$ by the identity
$$
 \tau u^3/(2l^2)+\tau l-3\tau u/2
     =\tau(l-u)^2(2l+u)/(2l^2).
$$
Suppose the isolated mark was missed. Between the adjacent used marks
or endpoints, respace the cuts independently on its two sides and
use the mark. For both side lengths above a fixed $L$ the two rounding
errors sum to less than $\delta$, a strict improvement.
[Clusters.stretch_gap, stretch_ceil and force_cut](../lean/HistogramAIC/Clusters.lean)
prove these scalar comparisons in **Lean**.

**Paper.** Divide the line into tiles of length $4L$. A successful
tile has just one mark, located in its middle half with discount at
least $\delta$. The independent successes have positive probability.
Cut at these forced marks. The optimum between each consecutive pair
is independent of the exterior, charging the left forced discount
once. No independence between neighbouring costs is needed.

For detail, in a two-sided tile sequence attach to each successful
tile the optimal cost through the next successful tile's mark,
less the starting discount, and to every other tile attach zero.
The mean per tile divided by $4L$ is the infinite-volume mean.
Indeed the finite optimum differs from the sum only at the two ends.
Distances in tiles to the next or previous success have geometric
tails. Conditional on success or failure in each tile the expected
mark count per tile is bounded. The value bound for (13) thus gives
bounded expected end error, including when the whole finite interval
has no success. This reasoning applies for every tilt under consideration.

Almost surely each stretch between forced marks has a unique bias
at tilt zero. Fix the two successful tile indices and the intervening
failures. Condition on counts and ordered rewards in these tiles.
Before testing success, the ordered locations have a density independent
of the rewards by the product intensity. Testing the tile events
restricts this density to measurable regions. Include the locations
of **both** forced endpoints among the random coordinates $y$.

For a subset of used marks and positive integer subdivision counts
$l_i$, the bias is $a\sum (y_{i+1}-y_i)^3/l_i^2$, using the successive
chosen locations including the endpoints. Write $y=r\theta$ in polar
coordinates. Along a ray, with $v=r^3$, the tilted candidate cost is
$$
 P_i+(1+q)v B_i(\theta)
$$
where $P_i$ depends only on the prices, rewards and design. At $q=0$
two candidates with different $B_i(\theta)$ can tie for at most one
$v$. Polar integration and a countable union over designs exclude all
such ties, even when several rewards equal $j^2$. This argument is
for each fixed $p$. It needs no simultaneous null set over prices.

Only finitely many designs have $P_i$ below any fixed bound, since
$\tau>0$ and the total available discount is finite. A fixed trial
therefore restricts the minimum to a finite list near tilt zero.
All active costs there have the same slope at zero and every strict
gap persists locally. The finite stretch optimum is consequently
affine in a neighbourhood of zero on almost every sample.

For domination let $G_0$ bound the total discount in a stretch.
Use any fixed trial $a_0$ and put $U=|P_{a_0}|+2v B_{a_0}+G_0$.
For $|q|\le1/2$ an optimal design has
$$
  -G_0+vB_i/2 \le P_i+(1+q)vB_i \le U-G_0 .
$$
Thus every active slope is bounded by $2U$. Testing an optimum at
each tilt against the other proves the same Lipschitz bound for the
minimum. For fixed tile indices and counts the radius is bounded.
To average over all stretches of length $t$, take the trial with
$\lceil t\rceil$ equal intervals and no interior discounts.
Its price in absolute value is at most $\tau(t+1)+G_0$ and its bias
at most $at$. This yields an integrable bound by the geometric tail
and tile count estimates. The trial can depend on the stretch since
it is held fixed only as the tilt varies. Differentiation under
expectation follows. For the integral over $x$ use instead the
uniform difference quotient bound from (13) per unit length,
which needs no uniform lower bound on the tile success probability.
This proves existence of $\partial_q H(p,0)$, including at $p=A$.

**Lean, conditional.** [Exceptional.mean_derivative](../lean/HistogramAIC/Exceptional.lean)
proves differentiation under the integral for fixed direction, prices
and rewards. It assumes a nonempty countable family of designs with
nonnegative biases, prices bounded below and finite price sublevel
sets, and a finite atomless measure on $v\ge0$ with finite first moment.
The same file proves the cubic scaling and the single-reward comparison
at a shared location.

**Paper.** Deriving that conditional law from the marked process and
averaging over the random stretches are the steps above that still
need formalisation.

### Bounds valid over the entire fitted list

Use $Q_k^0=d^3/k^2+\min(k,n)$. For every fixed large $B_0$ there
are constants $0<c<C<\infty$ such that outside probability
$O(n^{-B_0})$,
$$
 c Q_k^0\le m D_k\le C Q_k^0,\qquad
 m |S_k|\le C Q_k^0\quad(1\le k\le\lfloor1/w\rfloor).
 \tag{15}
$$
Here are the details, which also control the moments needed later.

* The interval Bernstein bound of section 3 holds with this failure
  probability by increasing its constant. In particular $Z=O(\log n)$
  in (8), and $m n^{1/3}\log n=o(d)$. Every interval of length
  $2w\log^4 n$ has bounded count with this failure probability.
  Cover by overlapping double cells and use the binomial factorial
  moment bound of a fixed sufficiently large order, since
  $m\log^4 n\le n^{-\eta/2}$ and $1/w\le n^2$ eventually.
  Thus $N_I\le C|I|/w$ for every allowed bin, by covering.
* Each bin contributes at most $C$ to $mN$. This follows from the
  bounded count for $|I|\le w\log^4 n$ and from Bernstein for
  larger bins, whose individual contributions are
  $O(m\log n+1/\log^2 n)=o(1)$. Moreover
  $m N\le Cn$ by summing $w N_I^2/|I|\le C N_I$ and the squared
  centring terms. Comparing to equal bins with $mB\le C d^3/k^2$,
  and absorbing half of $B$ using (8), proves both upper bounds.
  Here $Q_k^0\ge d$. Restricting to a sloping interval gives
  $mD_k\ge c d^3/k^2$ as before.
* For $k$ above a sufficiently large constant times $d$ and
  $k\le1/(2w)$, start from $\lceil d\rceil$ equal bins. At least
  $c_1 n$ observations can be chosen separated by $4w$ and at
  distance $2w$ from the grid and endpoints. Indeed delete the
  $O(d)$ observations near grid points and use greedy packing
  with the bounded counts. Isolate $\lfloor c_2\min(k,n)\rfloor$
  such observations in width $w$ for a small fixed $c_2>0$. This
  costs two bins each, leaves $mB\le C d$, and earns at least
  $1/2$ per isolation in $mN$. By (8) and refinement to the
  desired count the fitted $-mS_k$ is at least
  $c_3\min(k,n)-C d$. Since $-mS_k\le mD_k+o(d)$, this proves
  the remaining lower bound above a large multiple of $d$.
  Up to that multiple the sloping interval suffices.
* For $k>1/(2w)$ use equal bins. Their raw score
  $n\int\hat g^2=(k/n)\sum N_I^2$ is at least $k$. The common
  reference costs $O(n)$, so $-mS_k\ge n/2-O(mn)-m$.

The deterministically bounded costs $|S_k|+D_k=O(n/w+n)$ permit
discarding the exceptional event in any fixed moment by choosing
$B_0$ large enough. In particular (15) already gives (7) and
uniform integrability on compact count ranges. For any partitions
with $k=O(d), B=O(T)$, (8) also gives $mX=o(d)$ uniformly on the
event above.

### The sample on a fixed block

Use consecutive length-$M$ blocks of the rescaled interval, with
one last block of length in $[M,2M)$. Fix $M\ge1$ first. Blocks at
a finite set of smooth-piece boundaries can be treated separately
at negligible cost. In each block enumerate unordered $j$-tuples
contained in the block with span less than $w j^2/A$ in original
coordinates. Place a raw mark at the rescaled leftmost observation
of each tuple. Record the other offsets in increasing order in units
of $w$ and use the reward of (13). Use the left endpoint of the
block in original coordinates for $x$.

In the **sample optimisation** allow one reward per location. Among
tuples with the same leftmost observation retain a maximiser of $g$,
breaking ties by the ordered sample indices. The retained tuple
witnesses the reward for the upper comparison, and its reward
dominates that of any discarded tuple there for the lower comparison.
Count **all** tuples before this reduction in the factorial moments.

The marked configurations converge in law to those of (13) on
any sequence of ordinary blocks with positions converging within
one piece. On two distinct blocks the limits are independent, even
when the macroscopic positions approach the same point. To check
this, integrate factorial moments. For a single tuple the ordered
density contributes $(n)_j w^{j-1}/d$ times a product of $j$ density
values tending uniformly to $f(x)^j$. Here $(n)_j$ is a falling
factorial. The right edge truncates an $O(dw)$ strip in rescaled
coordinates. Disjoint tuples give the product limit at any fixed
order by the same integration. A connected set of overlapping
distinct tuples involving $l>j$ observations has span $O(w)$ at
fixed order and contributes $O_M(b_l)=o(1)$. In particular two raw
marks sharing their leftmost observation need at least $j+1$ points
within $w j^2/A$. The probability of any such coincidence in one
block is $O_M(b_{j+1})=o(1)$. Hence the reduction preserves the block
limit and can only decrease mark counts. No claim that coincidences
disappear over the entire sample is needed. Decompose each overlap
pattern into its connected components. This proves convergence of
joint factorial moments on disjoint boxes with null boundaries.
The limiting independent Poisson counts are moment determinate
and all fixed moments of block mark counts are bounded. This gives
the stated point process convergence by finite subdivisions and
tightness of the total count.

Let $V_{n,M}$ denote (13) for these sample marks, still using the
frozen slope. On configurations with distinct interior positions it
is continuous in locations, rewards and slope, by the finite search
and the count bound. The preceding moment bounds give uniform
integrability also for pair products. Consequently
$$
 \frac1d\sum_{\rm blocks}V_{n,M}
   \ \longrightarrow\ \int_0^1 E V_M(x;p,q)/M\,dx
 \quad\text{in }L^1 .
 \tag{16}
$$
Indeed the means give Riemann sums and the variances of the averages
vanish by two-block convergence. The single and double block limits
are uniform in the corresponding positions by subsequence compactness
on each piece. The last block is negligible for fixed $M$.

There are also plentiful ordinary $s$-tuples. In any fixed open
subinterval of a block, count disjoint width-$w$ cells with at
least $s$ observations. Their expected number is at least a
constant times $b_s\to\infty$ by the binomial mass at $s$.
The variance is at most the mean by the same negative covariance
argument as in section 5. Applying this to a fixed finite mesh
and then refining shows that the maximum distance in the block
to such a cell tends to zero in probability, uniformly in the block
index. No independence between this property and the marks is needed.

### Comparing all partitions with the block model

For $p>A/2$ and $|q|\le1/2$, uniformly over $k\le C_0d$ and
$B\le C_0T$, we claim
$$
 (S+qB)/T+pk/d\ge H(p,q)-o_P(1).
 \tag{17}
$$
We give the comparison in $\Lambda$ units before dividing by $d$.

Call a bin short only if it is occupied and of width at most
$w\log^4 n$. All others have $o(1)$ noise in these units by (15)'s
proof, including empty small bins. On each short bin the noise is
$w N_I^2/|I|+o(1)$ uniformly. The sum of errors is $o(d)$.
Group observations into components by linking successive observations
at gaps at most $2w\log^4 n$. The expected number of observations
in components of size above $j$ is
$O(n(m\log^4 n)^j)=o(d)$. Indeed each such observation belongs to
a chain of $j+1$ with span at most $2j w\log^4 n$, and integration
of the ordered tuples gives this bound using $b_j=O(1)$.
Treat short bins in those components as ordinary, dropping their noise
at cost $o_P(d)$ by the bounded count per bin.

Split bins at the block edges, treating every bin cut there as
ordinary and discarding its noise. This adds at most $O(d/M+1)$
to the count and costs that order in lost noise on the good event.
Bias can only decrease. The new end fragments may be shorter than $w$,
which (13) permits. Within a block every remaining consecutive
run of short bins belongs to a single component and contains at
most $j=s+1$ observations altogether. Treat runs at the two block
ends as ordinary as well, at bounded cost per block. The block is
longer than a run for large $n$.

Collapse each interior run to one cut between the ordinary bins on
its sides. With $l$ short bins in a run the price available for this
cut is $p+lp$ less the run reward. The leading $p$ is the price for
the ordinary interval on its left. Here is the complete comparison.

* One bin containing at most $s$ points earns at most $A$.
  With $j$ points and reward above $A$ its leftmost observation is
  a recorded mark. Collapse at that point. Its reward is at most
  $g$, since its length is at least the span and at least $w$.
* With $l\ge2$, the positive counts $r_i$ are at most $s$.
  The sum of squares is at most
  $(s+1)\sum r_i-ls\le s^2+1$ by $(r_i-1)(s-r_i)\ge0$.
  Since $p>A/2\ge2$, $p+lp-(s^2+1)\ge\tau$. These runs need
  no special mark.
* Ordinary boundaries cost $p\ge\tau$, as does the last interval.
  Additional discounts in (13) can only help the lower comparison.

**Lean.** [Clusters.price_eq, split_reward and split_price](../lean/HistogramAIC/Clusters.lean)
give the price identity, the squared count bound and the comparison
for a split cluster.

**Paper.** Filling the collapsed lengths increases bias by $o(d)$
for fixed $M$. Within a block, expanding an ordinary bin while using
its old mean costs at most $C_M$ times the added rescaled length
by Lipschitz continuity and $mn=d^3$. The total added length is
$O(d^2 w\log^4 n)=o(d)$. For any tiling within an ordinary block
the original approximation cost in $\Lambda$ units differs from
$\sum a t_i^3$ by $o(1)$ uniformly by the modulus of continuity of
the derivative, since $\sum t_i^3\le M^3$. Blocks crossing a piece
boundary have bounded error for fixed $M$. Dropping the cross term
by (8), summing and using (16) gives (17) by taking $M$ large
after the sample limit. The same bound on the last block uses
$(2M)^3$ in place of $M^3$.

### Recovering exact counts

We detail the upper comparison because a price can support an interval
of counts. Work at $q=0$. For fixed $M,p$ take a minimising design in
each sample block of (13), assigning one of the three cut types
attaining its cost. Its nominal number of bins is the count of ordinary
intervals plus one for every cut assigned a short bin. Include a
fictitious extra bin at the terminal endpoint if $\tau=2p-A<p$.
This makes the priced design affine in price with slope its nominal
count when the types are held fixed.

These designs can be implemented with actual histograms, with total
priced cost at most $\sum V_{n,M}+O(d/M)+o_P(d)$ in $\Lambda$ units.
The constant in the boundary term can be uniform over nearby prices.

1. Replace ordinary short-bin requests by nearby width-$w$ cells
   containing at least $s$ observations. For an exceptional mark use
   a bin containing its tuple of length within $o(w)$ of the maximum
   of span and $w$. The small enlargement deals with half-open ends.
   Both replacements move endpoints by $o_P(1)$ in block coordinates.
   Omit the fictitious terminal bin, accounting for $O(1)$ discrepancy
   per block in both price and count.
2. For fixed $M$, truncate the mark count and bound the smallest
   separation of marks from each other and the endpoints away from
   zero. Point process convergence makes the limiting expected
   fraction of omitted blocks arbitrarily small by choice of these
   cutoffs. At fixed cutoffs this fraction need not vanish. The
   optimal interval count is now bounded, and equal subdivisions
   between chosen marks keep all gaps bounded below. The ordinary
   cell property applies simultaneously to all requests. Thus the
   displaced ordinary intervals still have width at least $w$.
   The bias changes by $o_P(1)$ per block by the same continuity
   estimate as before. All requested rewards are attained up to
   $o_P(1)$ from below. Extra noise can only improve training cost
   once (8) is used.
3. On omitted blocks use a bounded-width equal partition in rescaled
   coordinates. The price, bias and lost reward in this replacement
   are bounded by $C_M(1+\#\text{marks})$, uniformly integrable
   by the moment bounds. First take the sample limit at fixed cutoffs,
   then send the separation cutoff down and the truncation up.
   Uniform integrability makes the expected average replacement cost
   vanish in these successive limits. Choosing the cutoffs to change
   sufficiently slowly with $n$ gives a vanishing fraction of omitted
   blocks and a vanishing average error in probability by Markov's
   inequality.
   The count discrepancy beyond the terminal convention is $o_P(d)$
   as well. These arguments apply to a fixed finite list of prices
   simultaneously. The counts sum to $O_P(d)$, uniformly as $M$
   grows by the bound for (13) and the first mark moment. No one
   block has count comparable with $d$ for fixed $M$, by the second
   moment and a union bound.

Fix a target $z'>0$ supported by $p=p_{z'}$ and choose
$0<\epsilon<p-A/2$. Let $V(s)$ be the sum of sample block values at
price $s$ and $K_-,K_+$ the sums of nominal counts at $p-\epsilon$
and $p+\epsilon$. Testing each fixed design at $p$ gives
$$
 K_-\ge [V(p)-V(p-\epsilon)]/\epsilon,\qquad
 K_+\le [V(p+\epsilon)-V(p)]/\epsilon .
$$
After division by $d$ the bounds bracket $z'$ in the successive
limits $n\to\infty$, $M\to\infty$, by (16) and the supporting
inequality. Switching individual blocks between designs changes
the count by $o_P(d)$ at a time. Hence a mixture approaches $z'$
to arbitrary tolerance, including the implementation errors.
At price $p$ every mixture costs at most $V(p)$ plus $\epsilon$
times the sum of all three nominal counts and the preceding
implementation errors. This follows block by block by testing the
$p$ design at the perturbed price. Those summed counts divided by
$d$ are bounded in probability uniformly for small $\epsilon$
and large $M$. Thus take $\epsilon$ small, then $M$ large, then
$n$ large. Equivalently use any fixed failure probability first
in the count bound and then send it down to zero.

For a target $z>0$ start with $z'$ slightly below $z$, then refine
to the exact desired count. This works up to $1/(2w)\gg d$ as in
section 5, and the one-unit fitting tolerance is negligible.
Continuity of $s_0$ and a finite mesh of targets give the upper
bound uniformly on compact count ranges. The matching lower bound
follows from (15) and (17) at a finite mesh of supporting prices.

### From training value to loss

For a fixed $z>0$ and any supporting $p$, the uniform score result
makes $S_k/T+pk/d$ arbitrarily close to $H(p,0)$ with high probability
on a sufficiently small fixed neighbourhood of $z$. In (17) take
small fixed tilts of each sign. Dividing by the tilts squeezes
$B_k/T$ there to within any prescribed tolerance of
$\partial_q H(p,0)$. First choose the tilts by differentiability,
then the neighbourhood and score errors. Thus $D=2B-S+2X$ gives
(14). Testing integer counts approaching $z$ proves independence
of the choice of $p$. Testing counts approaching each nearby point
proves continuity of $r$ by uniqueness of limits. A finite cover
and the uniform integrability from (15) give (6) with $s_0,r$.

**Lean.** [Clusters.score_to_bias and score_to_risk](../lean/HistogramAIC/Clusters.lean)
give the deterministic sequence argument. They assume differentiability
at zero, convergence of the priced score and the eventual tilted
lower comparisons to every tolerance. With vanishing cross term
and convergent normalised count they give the loss in (14).

**Paper.** Finally (15) implies $r(z)\ge c(z^{-2}+z)$ by taking
deterministic counts. The minimum exists and is positive. The
hindsight and deterministic-risk conclusions now follow from (6)
and (7) by the same argument as in section 5.
