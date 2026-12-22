# The local knot process at a stationary point

This is a written argument for the two-resolution **count** pilot.
It gives a subsequential distribution and a local risk formula, not
a global second-order optimal shrinkage coefficient. It also explains
why inserting an independent uniform quantile offset is an extra
modeling assumption.

## 1. Constants and random fields

Use the [stationary-point assumptions and pilot](stationary-points.md)
with all critical points in the open interval. In brief, $f\in C^3$,
$f$ is bounded below by a positive constant, and $Z=\{f'=0\}$ is
finite, nonempty, with $f''(z)\ne0$ there. Use $n$ observations, $K$
even, $h=1/K$, $K^5/n\to\kappa\in(0,\infty)$ and $r=n^{1/3}$.
There is no screen or linear endpoint replacement. The debiased,
positive-part square-root slope pilot $U$ averages the two nested
resolutions $K$ and $K/2$. Put
$$
a=(f'^2/(6f))^{1/3},\quad A=\int a,\quad B=\max(1,A),
\quad A_z=\int_0^z a,\quad p_z=A_z/A.
$$
For deterministic $0\le t=o(h^{2/3})$ use
$q=(1-t)U+t\max(1,\int U)$ and the rounded total count
$m=\max(1,\operatorname{round}(r\int q))$ as in the
[discrete theorem](discrete-shrinkage.md). This includes zero and
the entire range of near-optimal weights bounded there. Define
$$
A_t=(1-t)A+tB,\qquad A_{z,t}=(1-t)A_z+tBz.
$$

Pass to a subsequence with limits of the following deterministic phases:
$$
(z/h)\bmod 2\to\theta_z,\qquad
\{r A_t\}\to\beta,\qquad \{r A_{z,t}\}\to\beta_z .
$$
Here braces denote fractional parts. Endpoints of the phase range
are identified. The phases need not be independent or freely specifiable.

For each $z$, let $s_z=f''(z)/\sqrt{f(z)}$, $c_z=(s_z^2/6)^{1/3}$.
In coordinates $y=(x-z)/h$, fine cells start at $j-\theta_z$,
$j\in\mathbb Z$, paired from even $j$. Take independent standard
normals $G_{z,j}$, also independent across critical points. Suppress
$z$ in subscripts locally. At a fine interface $v=j-\theta_z$ use
the slope $s_z v+\sqrt\kappa(G_j-G_{j-1})$. At even interfaces the
coarse slope is
$$
s_z v+\tfrac{\sqrt\kappa}{4}(G_j+G_{j+1}-G_{j-2}-G_{j-1}).
$$
At each resolution average the squares of the two incident slopes,
subtract $2\kappa$ at fine or $\kappa/4$ at coarse resolution,
take the positive part, divide by six and take the cube root.
Let $W_z$ be the mean of these two step functions. Define
$$
E_z^\pm=\kappa^{-1/3}\int_{\mathbb R_\pm}
 (W_z(y)-c_z|y|^{2/3})\,dy,
$$
where these are improper integrals, with limits in $L^1$.
The integrals should not be split into two infinite integrals.
Set
$$
E=\sum_z(E_z^-+E_z^+),\qquad
E_{<z}=\sum_{v\in Z,\ v<z}(E_v^-+E_v^+)+E_z^-.
$$

## 2. The local limit

**Proposition.** Jointly for the finitely many stationary points,
$$
m-\lfloor rA_t\rfloor\ \Rightarrow\ \operatorname{round}(\beta+E),
$$
and the rescaled final knots $(\tau_j-z)/h$ converge locally in law
as point measures to the solutions of
$$
\boxed{\displaystyle
\Phi_z+\kappa^{-1/3}\int_0^y W_z(v)\,dv\in\mathbb Z,\qquad
\Phi_z=\beta_z+E_{<z}-p_z E+
p_z\big[\operatorname{round}(\beta+E)-\beta\big].}
$$
The phase is only used modulo one. It involves the same Gaussian
variables as the local slope process. The limit is a randomly shifted
integer lattice in cumulative intensity coordinates, with a *coupled*
shift. In particular, the width of the bin containing $z$, divided
by $h$, converges along the subsequence to the distance between the
nearest solutions on opposite sides of zero.

### Proof of localization

On any fixed finite set of pilot cells around the stationary points,
the joint multinomial CLT and Taylor expansion from the
[local Gaussian calculation](stationary-points.md) give
$h^{-2/3}U(z+h\,\cdot)\Rightarrow W_z$ locally in $L^1$.
The standardized cross covariances between different fine cells are
$O(h)$, so disjoint limiting stencils are independent. Also
$h^{-2/3}a(z+hy)\to c_z|y|^{2/3}$ uniformly on compact sets.
Since $rh^{5/3}\to\kappa^{-1/3}$, these facts handle bounded local
windows. To obtain the phase we must also control all the remote cells.

Here is the required cancellation bound. On a segment in a shell
$D\le\operatorname{dist}(x,Z)\le 2D$, $D\ge C h$, length $O(D)$,
$$
\mathbb E\left|\int_{\rm segment}(U-a)\right|
\le C' h^2 D^{-1/3}. \tag{1}
$$
To see it, at either resolution $\ell=h,2h$ put
$\xi_i=(F_i-F_i^0)/\sqrt{F_i^0}$ for empirical and population heights.
Then $\|\xi_i\|_p=O_p(h^2)$ for every fixed finite moment order $p$
(the subscript on the bound indicates dependence on $p$).
On full interior cells with midpoint $x_i$ and $s=f'/\sqrt f$,
the intensity at that resolution is
$$
a(x_i)+\frac{a(x_i)}{3s(x_i)}
 \frac{\xi_{i+1}-\xi_{i-1}}{\ell}+\epsilon_i,\qquad
\mathbb E|\epsilon_i|\lesssim h^2 D^{-4/3}.
$$
This is the prefix calculation in [the discrete proof](discrete-shrinkage.md)
in mean rather than with a simultaneous logarithmic bound. Explicitly,
on the event of incident slope errors below a sufficiently small
multiple of $D$, the opposite deterministic first-order shifts cancel.
The mean absolute quadratic remainder before the cube root is $O(h^2)$.
The squared perturbation of the pooled square has expectation
$O(D^2h^2+h^4)$, and the second derivative of the cube root there is
$O(D^{-10/3})$. The complementary event costs at most
$C D^{2/3}e^{-c(D/h)^2}$ by Cauchy-Schwarz, the local Bernstein tail
and slope moments. This is absorbed by the stated bound.

Sum with weights $\ell$. The coefficient $a/(3s)$ has supremum and
total variation $O(D^{-1/3})$ on the shell segment. Summation by
parts moves the difference onto this coefficient, costing
$O(h^2D^{-1/3})$ in mean including the two boundary terms. The
integrated remainder and midpoint quadrature have the same bound
since $|a''|\lesssim D^{-4/3}$. The finitely many partial or one-sided
cells cost $O(h^2 D^{-1/3})$ by the first-order slope bound. This
proves (1).

Sum (1) on dyadic shells outside distance $Rh$ of all stationary
points. After multiplying by $r$, the tail is $O(R^{-1/3})$ in
$L^1$, also for a prefix ending at a critical point. For the limiting
field the identical bound on each fixed annulus follows by convergence
on compact windows and lower semicontinuity of absolute moments.
Thus the improper integrals exist in $L^1$ and truncation gives the
joint limits
$$
r\int(U-a)\Rightarrow E,\qquad
r\int_0^z(U-a)\Rightarrow E_{<z}.
$$
The same limits hold for $q-[(1-t)a+tB]$ by the Lipschitz property
of the maximum and $t\to0$. In local windows the added intensity
vanishes after rescaling since $t=o(h^{2/3})$.

### Proof of inversion and treatment of ties

The variable $E$ has no atoms. To justify this despite zero pilot
cells, vary one far-right fine Gaussian $G_j$ in the field for a
fixed critical point. Only finitely many cells change. With probability
tending to one as $j\to\infty$ over the other coordinates, every
affected pooled square at both resolutions stays strictly above its
subtraction threshold for **every** value of $G_j$. For a neighboring
cell there is an unaffected slope of magnitude asymptotic in probability
to $|s_z j|$. For the central cell the two incident slopes change
with opposite coefficients, and their sum has magnitude asymptotic
to $2|s_z j|$. The same argument applies to the central coarse cell.
On this event the affected contribution is real analytic and nonconstant
in $G_j$, growing like a positive multiple of $|G_j|^{2/3}$ at infinity.
The unaffected improper remainder is measurable in the other coordinates
by its $L^1$ construction. Conditional atom probabilities are therefore
zero on this event. Let $j\to\infty$.

Expand $m\int_0^z q/\int q$ using the two mass limits above.
Rounding is continuous almost surely at $\beta+E$ by atomlessness,
and the expansion modulo one gives exactly $\Phi_z$. The increments
from $z$ to $z+hy$ converge jointly and uniformly on compact sets
to $\kappa^{-1/3}\int_0^y W_z$. The limit tends to opposite infinities
on the two tails since the deterministic slope grows linearly while
$G_j/j\to0$ almost surely.

For any fixed local coordinate $y$ the limiting cumulative value
almost surely avoids integers. Vary a far-right Gaussian beyond $y$
in this same field. On each possible rounded-count branch the
unrounded remote contribution to that value has coefficient $-p_z\ne0$,
so the analytic argument again applies, taking a countable union over
branches. Apply this to $0$, all limiting pilot interfaces and fixed
window endpoints. No flat portion can coincide with a knot level.
Each integer crossing is therefore unique, and uniform convergence
on compact windows gives convergence of the interior crossings and
their number away from window endpoints. Increasing the window gives
the neighboring knots around zero. This proves the proposition.

## 3. Consequences for shrinkage and alignment

A perturbation $t\mapsto t+c/r$ (when admissible) leaves $W_z$
unchanged but shifts the limiting phase by
$$
cB(z-p_z)+p_z\{\operatorname{round}(\beta+E+c(B-A))
                  -\operatorname{round}(\beta+E)\},
$$
where the braces in this display group the difference. This follows
by using the same unwrapped centering for both rounded bin counts.
If $A>1$, the count does not change with high probability. A change
in weight of order $n^{-1/3}$ can then translate the local lattice
by order one whenever $z\ne p_z$. For a symmetric single minimum at
$z=p_z=1/2$, the translation vanishes in this regime. This identifies
a sensitivity scale, not an optimal weight.

For that symmetric case, along grids with $K$ divisible by four,
the formula simplifies to
$$
\Phi_{1/2}=\frac{m_{\rm lim}\bmod 2}{2}
            +\frac{E^- - E^+}{2}\pmod1.
$$
Here the parity is the limiting random parity of the rounded total,
taking a subsequence fixing the parity of $\lfloor r A_t\rfloor$.
The two error terms can share Gaussian coordinates at the center.

**Why uniform phase is not a general law.** In this symmetric
aligned case let the fixed design constant $\kappa$ tend to zero
*after* taking the local limits. Then $E^--E^+\to0$ in probability.
Indeed the noiseless field is symmetric. On either half-line the
change of the unscaled field integral from its noiseless value is
$O(\sqrt\kappa+\kappa)$ in mean absolute value. To see this, the
noiseless pooled square is bounded below by $c(1+j^2)$ on each
resolution because the two incident slope coordinates differ by a
nonzero constant. Expand the two-variable function
$(( (v_1^2+v_2^2)/2-\delta)_+/6)^{1/3}$ at the noiseless slopes
and $\delta=0$. The noise-linear terms have coefficients of order
$(1+|j|)^{-1/3}$ multiplying first differences of normals, with
coefficient differences $O((1+|j|)^{-4/3})$ by differentiation.
Summation by parts thus costs $O(\sqrt\kappa)$ in $L^1$. The expected
absolute remainder per cell is $O(\kappa(1+|j|)^{-4/3})$ by the
Hessian and threshold derivative on perturbations below half the
noiseless norm, and the Gaussian tail on the complement. Sum and
multiply by $\kappa^{-1/3}$ to get $O(\kappa^{1/6})$ for the
difference. Hence $\mathbb E\cos(4\pi\Phi_{1/2})\to1$ regardless
of parity. A uniform phase would give zero. This example concerns
the family of resolutions, not a claim about the marginal phase
at the simulation value $\kappa=1024$.

## 4. Local loss for the actual reused counts

For a limiting bin $I=[l,u]$ in $y$ coordinates let $w=u-l$,
$c=(u+l)/2$, and $v_j$ be its overlap length with local fine cell
$j$. For any fixed finite set of neighboring bins counted outward
from the bin straddling zero, the conditional expected integrated
losses on those bins, multiplied by $n$, converge jointly in law to
$$
\boxed{
\frac{f''(z)^2}{\kappa}
\left(\frac{c^2w^3}{12}+\frac{w^5}{720}\right)
+f(z)\left[1+
 \frac{(\sum_j v_jG_{z,j})^2-\sum_j v_j^2}{w}\right].}
$$
Indeed Taylor expansion gives the local quadratic approximation term
since $nh^5\to1/\kappa$. In the [conditional count identity](discrete-shrinkage.md)
the pilot probabilities are asymptotic to $hf(z)$ and the intersection
probabilities divided by $h$ converge to $f(z)v_j$. The count residuals
$(C_j-np_j)/\sqrt{nh}$ converge jointly to $\sqrt{f(z)}G_{z,j}$.
Substitution on compact windows followed by localization proves the
formula. For independent refill the entire second term becomes $f(z)$.
The random overlap lengths depend on these same normals. Replacing
the square by its independent-grid expectation is unjustified.

This is finite-window convergence in distribution. To obtain a global
next-order expected loss one must control expectations and the tails
of the centered loss over growing windows, including the remote
count-reuse terms. These steps are not claimed here.

## 5. Diagnostic

[phase.R](../sim/phase.R) simulates 8,000 multinomial pilots per resolution
for $f=1/2+6(x-1/2)^2$, $n=K^5/1024$, $t=0$. The
[summary](../sim/phase.csv) reports distances in units of one pilot cell,
the standard deviation of the rounded count and Fourier diagnostics.
At $K=512$, the parity-adjusted mean cosine is 0.0628 (Monte Carlo
SE 0.0078). The [figure](../sim/phase.png) separates the two parities.
A marginal phase close to uniform can mask dependence on the bin count.
