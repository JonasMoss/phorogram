# Second-order risk and a single shrinkage weight

See [the stationary-point theorem](stationary-points.md) for the different
rate caused by zero cells of the debiased pilot near extrema.

## Scope and conclusion

This note analyzes the two-resolution pilot in [balanced.R](../sim/balanced.R)
with the uniformity screen off, full pilot size $n$, no extra mixing,
and **before** the optional linear endpoint replacement. We distinguish
three objects:

1. The continuous allocation criterion $J$, whose optimal weight we derive.
2. The MISE on the rounded quantile grid with an independent refill, for
   which the leading second-order correction is derived below.
3. The full-data histogram with endpoint replacement, which is assessed
   numerically. The [uniform sampling theorem](uniform-sampling.md)
   controls only its leading order.

Let $f\in C^4[0,1]$ be a probability density, $f\ge c>0$ and
$|f'|\ge c>0$. These regularity conditions deliberately exclude stationary
points and density zeros. Write $K$ for the even fine pilot resolution,
$h=1/K$, $\kappa=\lim K^5/n\in(0,\infty)$ (1024 in our schedule),
$s=2(\sqrt f)'$, $a=(s^2/6)^{1/3}$ and
$$
J(q)=\int_0^1\left(\frac{f'^2}{12q^2}+fq\right),\qquad
w=3f/a,\qquad B=\max(1,\int a),\quad d=B-a.
$$
Let $U$ be the equally weighted mean of the fine and coarse pilot
intensities as defined in [the full-sample theorem](full-sample.md).
Use $\hat B=\max(1,\int U)$ and $q_t=U+t(\hat B-U)$.
Set $R(t)=\mathbb E J(q_t)$. Take $t\in[h^3,1]$ to keep the criterion
finite even on rare samples with zero estimated slopes. The lower
endpoint can be any fixed power $h^p$ with $p>2$.

**Proposition.** With $G,H,M$ given below, uniformly for bounded $z\ge0$,
$$
R(h^3+zh^2)-R(h^3)
=h^4\left(Gz+\tfrac12Hz^2\right)+o(h^4).
$$
If $H>0$, the minimizing deterministic weight satisfies
$$
\boxed{t_{\rm opt}=h^2[-G/H]_++o(h^2).}
$$
The reduction relative to $h^3$ is $h^4[-G]_+^2/(2H)+o(h^4)$.
Thus even in this regular case a positive leading coefficient is
conditional on the sign of $G$. If the oracle equals its reference
everywhere, $H=0$ and the formula does not apply.

The distinction between risk levels and risk differences is important.
For $t=O(h)$ in the allowed range,
$$
R(t)=J(a)+\tfrac12 h^2\int w M+\tfrac12 Ht^2+o(h^2).
$$
The leading pilot cost has order $h^2$, but the gain from optimizing
a small weight has order $h^4$. Stopping at the first display of
second-order cost alone would miss the optimal weight.

## Coefficients

Put $b=f''/(24\sqrt f)$ and
$$
D=\frac{s'^2}{4}+\frac{s s''}{3}+2s b',\qquad
M=\frac7{48}a'^2+\frac{11\kappa}{144}\frac{a^2}{s^2}.
$$
For a smooth test function $\phi$, define
$$
\begin{aligned}
L(\phi)={}&\int \phi\frac{a}{s^2}
 \left(\frac56 D-\frac{\kappa}{8}\right)
 -\frac5{24}\int\phi'a'-\frac5{48}\int\phi a''\\
&+\frac54\{\phi(0)a'(0)-\phi(1)a'(1)\}.
\end{aligned}
$$
Then
$$
\boxed{
H=\int wd^2,\qquad G=L(wd)-\int w(1+2d/a)M.}
$$
All integrals without limits are on $[0,1]$. The last factor in $G$
contains a term from the third derivative of the risk. Treating the
problem as ordinary quadratic shrinkage of an unbiased pilot would
omit this term and the whole weak bias $L$.

## Derivation of the pilot moments

Write $e=U-a$. We need the two weak expansions
$$
\mathbb E\int\phi e=h^2 L(\phi)+o(h^2),\qquad
\mathbb E\int\phi e^2=h^2\int\phi M+o(h^2).
$$

**One resolution.** For cell width $\ell=h,2h$ evaluate smooth
quantities at the cell midpoint $x$. If $F^0$ is the population
histogram height, then $2\sqrt{F^0}=2\sqrt f+\ell^2 b+O(\ell^4)$.
The deterministic right and left incident slopes, both oriented to
the right, are
$$
s\ \pm\ \ell s'/2+\ell^2(s''/6+b')+O(\ell^3).
$$
Thus their mean square is $s^2+\ell^2D+O(\ell^3)$.
Let $\xi_j=(F_j-F_j^0)/\sqrt{F_j^0}$. The linearized noise in a
slope is the adjacent difference of $\xi$ divided by $\ell$.
Writing $v_\ell=1/(n\ell^3)$, each slope has variance
$2v_\ell+o(h^2)$, exactly the order subtracted by the code.
The residual in each linearized slope is $O_{L^p}(h^3)$ for every
fixed finite $p$: the height error is $O_{L^{2p}}(h^2)$ by binomial
concentration, and the pseudocount in height units is $O(h^4)$.
Taylor expansion on the event of heights bounded away from zero
suffices, as the complement has exponentially small probability.

The pooled, debiased square has leading random term
$s(\xi_{j+1}-\xi_{j-1})/\ell$, of variance $2s^2v_\ell+o(h^2)$.
Here the multinomial covariance of the vector $\xi$ is
$I/(n\ell)-uu^\top/n$ with $u_j=\sqrt{F^0_j}$. The rank-one correction
is negligible in these leading differences. Expanding the cube root,
the expected interior cell intensity minus $a(x)$ is
$$
\frac{a}{3s^2}\ell^2 D-\frac{2a}{9s^2}v_\ell+o(h^2).
$$
At the two end cells only one slope is available. The corresponding
biases start with $+\ell a'/2$ on the left and $-\ell a'/2$ on the
right, with remainders $O(h^2)$. As $|s|$ is bounded below, hitting
the positive-part cutoff has probability smaller than any inverse
power of $n$ by Bernstein's inequality. The Taylor remainders are
uniform in cell index by the moment bounds above.

**Integration and averaging.** Replacing $a$ by midpoint values
inside the integral against $\phi$ adds
$-\ell^2\int(\phi'a'/12+\phi a''/24)+o(h^2)$.
The shift from $2\sqrt{F^0}$ above is already included in $D$.
Averaging over $\ell=h,2h$ gives mean squared width $5h^2/2$
and mean $v_\ell=9\kappa h^2/16+o(h^2)$. The outermost-cell biases
contribute the endpoint term in $L$.

For the squared error, the deterministic displacement on a fine cell
is, up to sign, the within-cell displacement plus $h/4$ or $-h/4$,
because the two midpoint approximations are averaged. Its mean square
is $h^2(1/12+1/16)=7h^2/48$. Endpoint cells have total length $O(h)$
and contribute $O(h^3)$ here.

The two noise terms use the **same** observations. In units of
$v_h$, the variances of the fine and coarse centered differences
$(\xi_{j+1}-\xi_{j-1})/\ell$ are $2$ and $1/4$ to leading order.
Their covariance is $1/4$: one fine neighbor occurs in the corresponding
signed coarse neighbor with coefficient $1/2+O(h)$ from averaging
heights and another factor $1/2$ from the width. The other neighbor
is inside the central coarse cell. Thus averaging gives the factor
$(2+1/4+2/4)/4=11/16$. Multiplying by $(a/(3s))^2$ yields the noise
term of $M$. These calculations prove the two weak expansions.

Finally $\|\hat B-B\|_{L^2(\Pr)}=O(h^{3/2})$. Indeed the integrated
linearized noise is a weighted sum of the $\xi_j$ with bounded
coefficients after the cell width cancels the difference denominator.
Its variance is $O(K/(nh))=O(h^3)$ at either resolution, by the
covariance formula. Integrated remaining terms are $O_{L^2}(h^2)$
by the same Taylor estimates and midpoint quadrature. The maximum
with one is Lipschitz.

## Optimization

For the pointwise loss $j_x(q)$ one has
$j'_x(a)=0$, $j''_x(a)=w$, $j'''_x(a)=-4w/a$.
On a simultaneous good event all pilot errors are $O(h\sqrt{\log n})$
and $q_t$ is bounded above and below by positive constants. The
failure probability can be made $O(n^{-B_0})$ for any fixed $B_0$
by increasing the concentration constant. Off this event $q_t\ge h^3$
and all relevant quantities have polynomial bounds. Thus expansion
under the expectation is valid even at the lower endpoint.
For $t=h^3$,
$$
R'(t)=\mathbb E\int\{w e d-w(1+2d/a)e^2\}+o(h^2).
$$
Indeed $q'_t=d-e+(\hat B-B)$ and the extra product with $e$ has
expectation $O(h^{5/2})$ by Cauchy-Schwarz. The integrated cubic
remainder is $O(h^3)$. Also $R''(t)=H+o(1)$ uniformly as $t\to0$
in the allowed range. The two weak expansions now give the displayed
local risk difference. Convexity of $J$ along the mixture and a
positive derivative at a sufficiently large fixed multiple of $h^2$
localize every minimizer. The level expansion follows by the same
Taylor argument since the integrated linear cross term is $O(th^2)$.

## What carries over to actual counts?

For a hypothetical **independent** refill of size $n$ on the pilot
grid, put $r=n^{1/3}$ and use $m=\max(1,\operatorname{round}(r\int q_t))$
equal-mass bins. For $h^3\le t=O(h)$,
$$
r^2\operatorname{MISE}_{\rm refill}
=J(a)-\|f\|_2^2/r+\tfrac12 h^2\int wM
+\tfrac12 Ht^2+o(h^2).
$$
Indeed on the good event the widths are comparable to $1/r$.
A symmetric Taylor expansion about each bin midpoint gives the
scaled squared bias $\int f'^2/(12Q^2)+O(r^{-2})$ for
$Q=1/(r|I|)$ on bin $I$. The scaled conditional variance is exactly
$\int fQ-\|Pf\|_2^2/r$, and $\|Pf\|_2^2=\|f\|_2^2+O(r^{-2})$.
The actual $Q$ equals the final-bin average of $q_t$ times
$1+O(1/r)$. Only $O(K)$ bins straddle pilot boundaries, so
$\|Q-q_t\|_2=O(r^{-1}+h\sqrt{(K/r)\log n})=o(h)$.
Since $j'_x(a)=0$ and $\|q_t-a\|_2=O_{L^2(\Pr)}(h)$, replacing
$Q$ by $q_t$ costs $o(h^2)$ in expected criterion. Polynomial bounds
control the exceptional event.

This does **not** transfer the optimal coefficient to the histogram.
Even $r^{-2}$ is larger than $h^4$. One would need a bound on
*differences* of grid errors as the weight changes, as well as a
sharper count-reuse analysis. The endpoint replacement switches by a
data-dependent comparison and requires its own expansion. Near a
stationary point or a zero of $f$ the cube-root Taylor expansion
need not be uniform. For instance a simple interior zero of $f'$ with
$f>0$ gives $a\asymp |x-x_0|^{2/3}$, so the regular calculation
cannot just be integrated through that point.

## Checks

[check_expansion.R](../sim/check_expansion.R) uses $f(x)=0.2+1.6x$,
$\kappa=1024$. It gives $G=-198.9384$, $H=0.3798324$, so the
predicted limit of $K^2 t_{\rm opt}$ is 523.75. Pilot multinomial
simulations (4,000 draws per resolution) give 829.8, 613.0 and 551.9
at $K=64,128,256$ respectively. This checks the trend, not accuracy
at ordinary sample sizes. The script integrates the continuous
criterion's derivative exactly in each pilot cell for this linear law.

[shrink_curve.R](../sim/shrink_curve.R) tests the actual unsplit histogram
with endpoint correction and no extra mixing on the twelve prior targets.
It uses 200 paired samples for each size and density. In
[the results](../sim/jh/shrink_curve.csv) the last column is the paired
standard error against the resolution rule. The best weight on a
grid is a retrospective diagnostic and its error estimate is optimistic
if used to select a rule on those same draws.
