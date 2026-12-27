# Parabolic excursions and the honest histogram constant

**Computer-assisted.** Section 4 gives $C<0.3527$ by repeating the
split in each bridge excursion and then removing knots across block
boundaries. Other AI agents checked the recursion and the rational
certificate. No human has read this. The probability argument is on paper.

We use the definitions and existence proof in [the Brownian note](brownian-constant.md).
For a partition P of a path W write

    V(P) = sum_I ( |I|³/12 + (Δ_I W)²/|I| ).

There are three distinct questions. Section 1 solves the fixed-endpoint
refinement problem. Sections 2–4 give an Airy formula and an improved
upper bound. Section 5 gives an exact positive-correction series for the
full constant using ordinary integrals, including knot relocation. It is
not a reduction of the full answer to a single Airy law.

## 1. What the parabolic test really proves

On a chord of length L subtract its straight line from the path and call
the result r. Let q(t)=t(L-t)/2. The cost change on inserting t is

    L/[t(L-t)] * (r(t)²-q(t)²).

**Lemma.** No finite refinement of this chord helps if and only if
|r(t)| ≥ q(t) at every allowed interior site. The allowed sites may be
a grid or the full interval.

Necessity follows from the one-split calculation. On any proposed refinement
let R and H interpolate the values of r and q linearly at its knots.
The increase of the squared-increment cost is integral R'². The saving
of cubic cost is integral H'², because q'(t)=L/2-t and the within-piece
squared error in approximating q' by its mean is length³/12. Interpolating
|r| instead can only decrease the energy by the reverse triangle inequality.
The resulting interpolant is H+g, with g nonnegative and zero at both
endpoints. Since H is concave, integral H'g' ≥ 0 by summing the downward
slope jumps against g. Thus integral R'² ≥ integral H'².

Similarly, no coarsening helps if and only if consecutive slopes p_i,p_{i+1}
satisfy |p_i-p_{i+1}| ≤ (h_i+h_{i+1})/2. This is the pairwise merge test.
Telescoping bounds every slope difference by the distance of the corresponding
midpoints. Within a merged block, the saving in squared-increment cost is
the length-weighted sum of squared deviations of slopes from their mean.
The cubic increase is the analogous sum for midpoints. Use the pairwise
variance identity to compare them.

**Relocation is a separate condition.** On [0,2] take successive knot
values 0, 2/5, 0 at times 0,1,2. On the first unit interval add q to
the chord, on the second subtract q (in local coordinates). Both tests
pass. The cost is 73/150. Moving the middle knot to 6/5 gives height
6/25 and cost 23/75, strictly smaller. The phenomenon survives small
increases in the two arch amplitudes. Thus the two local tests cannot
characterize global optimality even on a finite grid containing these sites.

## 2. Exact law for the critical curvature

An excursion is taken in absolute value. Let e_L be a standard Brownian
excursion of duration L, with Brownian generator (1/2) d²/dx². Put

    Z = inf_{0<t<L} e_L(t)/q(t),       U = argmin e_L(t)/q(t).

The minimum is interior almost surely. Near either endpoint the ratio
diverges by the three-dimensional Bessel bridge representation, time
inversion and transience of three-dimensional Brownian motion. Uniqueness
also follows from the variation argument below.

Let Ψ(s) = E exp(-s integral_0^1 e_1(t)dt). For z≥0,

    P(Z≥z) = exp(-z²L³/24) Ψ(z L^(3/2)).                         (1)

Indeed for a smooth barrier g with endpoints zero the bridge translation
formula, conditioned to stay positive, gives

    P(e_L≥g) = exp(-integral g'²/2) E exp(integral g'' e_L)

for nonnegative g. To justify conditioning, start with a bridge from ε
to ε. Divide the probability of staying above g by that of positivity,
translate by g, use integration by parts against the centered bridge,
and send ε down to zero. Positive bridges converge to the excursion by
the killed heat kernel representation (equivalently the 3D Bessel bridge).
For the concave barriers used here the exponential factor is bounded
up to the vanishing endpoint correction. One may squeeze using nearby
multiples of g: weak convergence first identifies the distribution at its
continuity points, then continuity of the formula rules out atoms at
positive levels. Put g=zq and use integral q'²=L³/12.

The classical excursion-area transform is

    Ψ(s) = sqrt(2π) s sum_{j≥1} exp(-2^(-1/3) a_j s^(2/3)),   s>0,

where Ai(-a_j)=0, a_j>0. See [Janson, equation (80)](https://arxiv.org/pdf/0704.2289).
Thus the probability of immunity to **every** internal refinement is

    P(Z≥1) = sqrt(2π) L^(3/2) exp(-L³/24)
               * sum_{j≥1} exp(-2^(-1/3) a_j L).

This describes an ordinary excursion conditionally on its length.
The excursion straddling a data-selected optimal gap need not have this law.

## 3. Joint law including the split location

For 0<u<L, z>0, the joint density of (Z,U) is

    exp(-z²L³/24) L^(3/2) Ψ(z u^(3/2)) Ψ(z (L-u)^(3/2))
    ------------------------------------------------------ .         (2)
                   2 sqrt(2π) sqrt(u(L-u))

Here are details of the shape derivative. Let K_t(x,y) be the killed
half-line heat kernel with potential z x (Feynman-Kac). Write
F(t,x)=∂_1 K_t(0,x), G(t,x)=F(L-t,x), and

    d_t = ∂_1∂_2 K_t(0,0) = sqrt(2/π) t^(-3/2) Ψ(z t^(3/2)).

The last equality follows by dividing by the zero-potential kernel for
a positive bridge with endpoints tending to zero. Write d_L^0 for the
same derivative at zero potential. By the semigroup property integral
F G dx = d_L, and M(t)=integral x F G dx is d_L^0 times the unnormalized
area-tilted expectation of e_L(t). The forward and backward heat
equations give, by integration by parts,

    M' = -integral F_x G dx,
    M'' = z d_L - F_x(t,0) G_x(t,0)/2 = z d_L - d_t d_{L-t}/2.

For instance the boundary term in the second differentiation is
(1/2)[F_x G_x - F_xx G]_0^infinity. Use times on compact subintervals
of (0,L), where the killed kernels are smooth up to zero with Gaussian
decay at infinity. Differentiate the barrier probability at zq in a
smooth interior direction b. The exponent derivative contributes
-z d_L integral b, while differentiating the tilted expectation contributes
integral b'' M. Their sum after the common normalization is

    -exp(-z²L³/24)/(2 d_L^0) integral b(t) d_t d_{L-t} dt.

To identify the location rigorously take b=q f with smooth compactly
supported f. Integrate the perturbed survival probability against a
smooth nonnegative test density in z supported away from zero. Pathwise
the upper threshold is min(e_L/q - ε f). Its right derivative is minus
the maximum of f on the minimizer set, its left derivative minus the
minimum. Both are bounded by ||f||_infinity. The two integrated derivatives
agree by the smooth formula (for small ε the barriers remain concave).
A countable separating family of f and test densities therefore gives
uniqueness almost surely. Substituting b=q f gives (2). Integrating over
u recovers minus the derivative of (1).

## 4. Recursive splitting and joining blocks

### One extra split per bridge excursion

On a length T block, take all zeros of the residual Brownian bridge as
in the earlier note. In each excursion also split at U if Z<1. The
saving in an excursion of length L is

    L U(L-U) (1-Z²)_+ / 4.

The zero-set construction is interpreted by limits of finite partitions.
Retain the endpoints of any finite list of excursions and their splits,
then approximate the remaining zero set by finite subsets. Pass to an
increasing list. All extra savings are nonnegative and bounded in total
by T³/12.

The normalized lengths x=L/T have mean counting measure dx/(2x^(3/2)),
as follows from the gap integral in Section 2 of the earlier note by
choosing a uniform time and undoing size bias. Given the zero set, the
absolute shapes have excursion law after rescaling. See the bridge
decomposition in [Pitman, Combinatorial Stochastic Processes](https://www.dpye.iimas.unam.mx/ramses/reservado/Pitman.pdf#page=93).
Using (2), substituting v=U/L and w=(Tx)^(3/2) z, gives

    C ≤ 1/T + T²/60 - T^(7/2)/(16 sqrt(2π)) times

    integral_[0,1]^3 x³ (1-z²) sqrt(v(1-v)) exp(-w²/24)
                   Ψ(w v^(3/2)) Ψ(w (1-v)^(3/2)) dx dz dv.           (3)

[Deterministic quadrature](../sim/parabolic_airy.R) gives about 0.4287105
at T≈3.64445. This number describes the upper bound, not the optimum.

### Repeating the split

A piece of length $h$ born at curvature $y$ has, above its own chord and
in the sign of its original excursion, residual $yq_h+e_h$, where
$q_h(t)=t(h-t)/2$ and $e_h$ has excursion law tilted by
$\exp(-y\int e_h)$. The initial curvature is zero. Split at the minimum
of the residual divided by $q_h$ if that minimum $z$ is below one.
Before the cutoff, the joint density of $z>y$ and the left length $u$ is
$$
\frac{ h^{3/2} e^{-(z^2-y^2)h^3/24}
  \Psi(zu^{3/2})\Psi(z(h-u)^{3/2})}
{2\sqrt{2\pi}\sqrt{u(h-u)}\Psi(yh^{3/2})}.
$$
Given this pair the children independently have the law just stated
with birth curvature $z$.

**Conditioning at the minimum.** In section 3 weight the barrier
probability by $\prod_i\exp(-c_i e_L(t_i))$ at finitely many distinct
interior times, with $c_i\ge0$. Take the variation $b$ supported away
from these times. Translation by $zq+\varepsilon b$ gives an extra
factor $\exp(-\sum_i c_i zq(t_i))$ and inserts multiplication by
$\exp(-c_i x)$ at time $t_i$ in the killed semigroup. Denote the
mixed boundary derivative of this product of kernels on $(s,t)$ by
$D_{s,t}$, using the marks in that interval. With the insertions before
and after the running time in $F$ and $G$, the same heat equations hold
between marks. Thus $M''=zD_{0,L}-D_{0,t}D_{t,L}/2$ on the support of
$b$, and the same cancellation gives (2) multiplied by
$$
e^{-\sum_i c_i zq(t_i)}
\frac{D_{0,u}D_{u,L}}{d_u d_{L-u}} .
$$
Here the denominator uses the original potential $zx$. Each ratio
$D/d$ is the expectation of the corresponding marks under the tilted
excursion law by the positive bridge limit in section 3. This identifies
the conditional path as $zq$ plus independent excursions on the two
pieces tilted by $\exp(-z\int e)$. Rational times and nonnegative
rational weights suffice by continuity and uniqueness of Laplace
transforms. The split misses every such time almost surely by (2).

For a parent born at $y$, use this calculation at curvature $z-y$ for
the excursion part, then apply its tilt. Since $\int q_h=h^3/12$, this
adds the factor $\exp(-y(z-y)h^3/12)/\Psi(yh^{3/2})$ and raises the
tilts on both children from $z-y$ to $z$, changing their normalizers
accordingly. Subtracting each child's chord replaces the parent's
parabola by the child's parabola of the same curvature. This proves the recursion.

**Termination.** Follow a branch from an initial excursion of length $L$
through $k$ splits. The intermediate $\Psi$ factors cancel. Bound the
remaining transforms and exponentials by one and each parent length
by $L$. Integrating the split fractions with density factor
$1/\sqrt{u(1-u)}$ gives $\pi$ each time. The ordered curvatures have
volume $1/k!$. Thus the expected number of depth-$k$ descendants is
at most $(L^{3/2}\sqrt{\pi/2})^k/k!$, counting both children.
Summing over $k\ge1$ gives $O_T(L^{3/2})$. Since the initial lengths
sum to $T$, only finitely many splits occur almost surely. Their
savings are realized in the limit of the finite partitions above.

### Expected cost through all generations

Set $H=T^{3/2}$. For a parent of length $h$ born at curvature
$Hy/h^{3/2}$, stop the splits at curvature $Hz/h^{3/2}$, $0\le y\le z\le1$.
Write $F_d(y,z)$ for $\Psi(Hy)$ times the expected sum of the $d$th
powers of the terminal lengths relative to $h$, for $d=1,3$. By scaling
this is independent of $h$ (one may start with $h=T$). In particular
$F_1(y,z)=P(y)=\Psi(Hy)$ and $0\le F_3\le1$. Write
$a=u^{3/2}$, $b=(1-u)^{3/2}$ for split fraction $u$, and
$\kappa(u)=1/\sqrt{2\pi u(1-u)}$. Then
$$
\partial_y F_d(y,z)=\frac{H^2}{12}yF_d(y,z)
 -H\int_0^1 \kappa(u) u^d P(by)F_d(ay,az)\,du,
\qquad F_d(z,z)=P(z).
$$
Indeed $e^{-H^2 y^2/24}F_d(y,z)$ is the no-split term
$e^{-H^2 z^2/24}P(z)$ plus the integral from $y$ to $z$ of
$H e^{-H^2t^2/24}\int_0^1\kappa(u)u^d P(bt)F_d(at,az)\,du$.
This follows from the first split density, with both children counted
by symmetry. The integral identity gives absolute continuity in $y$
and suffices for the estimates below.

A split at curvature $z$ reduces $B$ by some $\Delta B$ and adds
$z^2\Delta B$ to $Q$. Thus the final cost above the original block's
chord noise equals $\int_0^1 2z B(z)\,dz$ where $B(z)$ is the remaining
cubic cost at cutoff $z$. Each saving enters with weight $1-z^2$.
Integrating against the excursion count in section 4 gives the expected
cost per unit length before joining blocks,
$$
\frac1T+\frac{T^2}{24}\int_0^1\int_0^1
   x^{3/2} 2z F_3(0,zx^{3/2})\,dz\,dx .
$$

### Certifying the block cost

Set $T=25/4$, so $H=125/8$. The [certificate](../sim/parabolic_upper.py)
builds polynomials $p(y)$ and $f(y,z)$ of degree 200 for $P,F_3$.
It checks $p(0)=1$, $f(z,z)=p(z)$ exactly. In the differential
equations with the polynomials substituted throughout, the sums of
absolute coefficients of the residuals are below $10^{-50}$ for
$d=1$ and $10^{-25}$ for $d=3$. Both polynomial coefficient sums in
absolute value are at most $10^{10}$.

Here are the arithmetic details. For each term of total degree $i$
in $F_d$ and degree $j$ in $P$, the integral weight is
$$
\frac H{\sqrt{2\pi}}\,
\mathrm B\left(\frac{3i+2d+1}2,\frac{3j+1}2\right).
$$
With $S=10^{85}$ the program encloses each weight to within $3/S$
by half-integer gamma values and integer square roots. It bounds $\pi$
by Machin's formula with alternating series. Starting from degree
zero, it integrates the right side term by term in $y$ to get the next
degree, rounded to multiples of $1/S$. For $d=1$ use the initial value,
and for $d=3$ set the pure $z$ coefficient from the diagonal condition.
The check then subtracts the polynomial derivative from the full right
side, including degrees through 400, and charges an additional $3/S$
times the product of the two absolute coefficient sums for weight errors.

For the error bounds use $H\int\kappa(u)u^d\,du\le H\sqrt{\pi/8}<10$.
Up to the first error of one, $|p|\le2$ and $|P|\le1$. The running
maximum error for the first equation has Gronwall coefficient at most
$H^2/12+3\cdot10<51$, as both arguments are at most $y$.
Hence $\|p-P\|_\infty\le10^{-50}e^{51}<10^{-25}$ throughout.
For the second equation integrate backwards from the diagonal.
The integrating factor gives the multiplier
$e^{-H^2(t^2-y^2)/24}\le1$ for $t\ge y$. Use the supremum of errors
over gaps $z-y\le r$, since the gap $a(z-t)$ is at most $z-t$.
In the product error use $(p-P)f+P(f-F_3)$. The diagonal error, residual
and error from $p$ give, by Gronwall,
$$
\|f-F_3\|_\infty\le
(10^{-25}+10^{-25}+10\cdot10^{10}\cdot10^{-25})e^{10}<10^{-6}.
$$
In the block integral the $z^n$ coefficient of $f(0,z)$ gets weight
$4/((5+3n)(2+n))$. Adding $10^{-6}$ to the resulting sum bounds the
integral above. This gives less than $0.3567928$ per unit length.

### Moving across block boundaries

The split construction retains the zeros of the original bridge in the
limit. This lets us remove knots around every common boundary of adjacent
blocks. The following saving applies to any construction retaining those
zeros, even if it adds further knots inside the excursions.

Write $p,q$ for the two block slopes, $s=|p-q|$ and $h=\min(s,T/2)$.
Conditional on the slopes, look for bridge zeros at distances $ha,hb$
from the boundary in the two blocks, with $0<a,b\le1$. These repairs use
at most half a block on each side, hence their interiors are disjoint.
The old cost between the chosen zeros is at least $ha p^2+hb q^2$ by
Cauchy–Schwarz. Replacing that whole stretch by a single chord saves at least
$$
hs^2\frac{ab}{a+b}-\frac{h^3(a+b)^3}{12}
\ \ge\ hs^2 f(a,b),\qquad
f(a,b)=\frac{ab}{a+b}-\frac{(a+b)^3}{12}.
$$
We can keep the old partition when no saving is available. Work first
on finitely many blocks. Any finite list of chosen zeros can be included
in the finite approximations to the zero set without losing the splits.
Thus one may take the supremum of these savings before taking expectations.
The nonnegative maximum, with zero distances allowed and $f(0,0)=0$,
is measurable by compactness and continuity.

Given the slopes the two residual bridges, both viewed from the common
boundary, are independent standard bridges of duration $T$. Either one
has a zero at a normalized distance in $[l,r]\subset(0,1]$ with probability
$$
\frac2\pi\arccos\sqrt{\frac{l(T-hr)}{r(T-hl)}}
\ \ge\ H(l,r):=\frac2\pi\arccos\sqrt{l/r},
$$
by the [bridge calculation](brownian-constant.md#2-a-constructive-upper-bound-via-brownian-bridge-zeros).
The lower bound is independent of the slopes.

Here is a finite lower sum for the expected positive maximum of $f$
on the two zero sets. For each $y=n/(6N)$, $1\le n\le N$, and
$k=1,\ldots,K$, keep the grid points $a=i/M$, $1\le i\le M$,
for which two grid points $l\le r$ satisfy
$$
f(a,l),f(a,r)\ge y,\qquad l\le r\cos^2(\pi k/(2K)).
$$
When there are any, write $[L_k,R_k]$ for the interval spanned by the
kept points. Every real $a$ in that interval has witnesses $l,r$,
by interpolating the witnesses at the extremes. Indeed $f$ is concave
(the quadratic over linear term in $ab/(a+b)=(a+b)/4-(a-b)^2/(4(a+b))$
has a minus sign) and the ratio constraint is linear. Also $f(a,b)\ge y$
throughout $[l,r]$ in the second coordinate.

Consequently if the left bridge hits zero in $[L_k,R_k]$, the conditional
probability given that bridge of saving at least $hs^2y$ is at least
$k/K$. Summing these tail bounds for the conditional probability gives a
lower bound $K^{-1}\sum_k H(L_k,R_k)$ on the success probability given the
slopes, with empty intervals contributing zero. Summing again over $n$
with weight $1/(6N)$ gives a uniform lower bound $A$ on the normalized
mean saving. The [certificate](../sim/parabolic_upper.py) uses
$M=N=1200$, $K=2000$. It rounds $H$ down to certified multiples of $1/K$
in both steps using the degree 14 Taylor minorant of cosine, clipped at
zero before squaring. For each row, concavity permits bisection for the
outermost feasible $l,r$.

Finally $p-q\sim N(0,2/T)$. Put $x=T^3/16$. In the expectation of $hs^2$
substitute $z=Ts^2/4$ and bound $\sqrt{xz}\ge x$ on $z\ge x$. The saving
per unit time as the number of blocks tends to infinity is at least
$$
\frac{A}{T}\mathbb E[hs^2]
=\frac{8A}{\sqrt{\pi T^5}}
\left(\int_0^x z e^{-z}\,dz+\int_x^\infty\sqrt{xz}e^{-z}\,dz\right)
\ \ge\ \frac{8A}{\sqrt{\pi T^5}}(1-e^{-x}).
$$
The last factor uses a positive partial sum for $e^x$ in the denominator.
At $T=6.25$ this subtracts more than $0.0041776$ from the recursive
upper bound of $0.3567928$, giving **$C<0.3527$**.

## 5. An exact series for the global constant

The local test combines with global comparisons to give a deterministic
series free of Brownian expectations, pathwise optimizations and unknown
probability laws. The price is growing dimension. This is an exact
representation rather than an efficient numerical algorithm.

Set s=6^(1/3). At level n take T=s 2^n, m=4^n equal elementary intervals,
h=T/m. Let c_0=3/(2s). For n≥1 let θ range uniformly over the unit
sphere in the (m-1)-dimensional subspace perpendicular to the all-ones
vector in R^m. Set w_i=sqrt(h) sum_{j≤i} θ_j, w_0=w_m=0.
For every subsequence P of 0,...,m including both endpoints define

    b_P=sum lengths³/12,    d_P=sum squared w increments / lengths.

All time lengths include the factor h. Assign a radius interval J_P
by intersecting the following half-lines in y≥0.

* For each P-edge and each internal grid site require
  y r_w(t)² ≥ q(t)² using the residual from that edge's chord.
* At each retained interior knot require
  y (p_w-left - p_w-right)² ≤ (h_left+h_right)²/4, using w slopes.
* For each other partition R incomparable by inclusion with P require
  b_P + y d_P ≤ b_R + y d_R.

Here p_w-left and p_w-right denote the two adjacent slopes. The first
two rules replace **all** comparisons to refinements and coarsenings by
Section 1. The third handles knot relocations and mixed changes. These
tests are intersections of explicit linear inequalities in one variable.
For almost every direction, ties occur only at isolated radii: distinct
partitions project onto distinct spaces of blockwise constant increments,
so their bridge quadratic forms differ except on a null set.

For J=[l,u] set H_k(J)=P(k/2,u/2)-P(k/2,l/2), where P(a,x) is the
regularized lower incomplete gamma function. Empty intervals have H=0.
With ν=m-1 and normalized sphere measure σ define

    c_n = [1 + integral sum_P { b_P H_ν(J_P)
                        + ν d_P H_{ν+2}(J_P) } dσ(θ)] / T.

Then the full answer is

    C = 3/(2 cube_root(6)) - sum_{n≥0} (c_n - c_{n+1}).              (4)

Every correction is nonnegative. To verify the formula, project independent
standardized Gaussian increments onto the constant vector and its orthogonal
complement. The constant direction contributes a common cost of mean 1,
and the remaining path equals sqrt(y) w with y chi-square(ν) independent
of θ. The inequalities give exactly the active radii. Integrating the
affine cost in y gives the two gamma terms, including the truncated first
moment. At n=0 there is just one edge. Doubling T and halving h permits
concatenation of two previous solutions so c_n decreases. Each c_n≥C.

For clarity, convergence holds even along this simultaneous refinement
and growing horizon. Let M be the maximum over cells of the absolute
displacement from the left endpoint inside that cell. Starting from dense
finite optional sites including the grid, flatten each cell to its left
height while leaving grid sites fixed, then move internal sites onto their
left endpoints. The height and time inequalities in the earlier note give

    sqrt(c_n) ≤ sqrt(A(T)/T + 2 E M) + 2h.

The last step uses the triangle inequality in RMS. Here the cost is pinned
so equal-height sites collapsing at 0 are harmless. Reflection gives
P(M>v)≤4m exp(-v²/(2h)), hence E M ≤ a+h/a for a=sqrt(2h log(4m)).
Since A(T)/T=C+O(1/T), the remaining series tail c_n-C is
O(sqrt(n+1) 2^(-n/2)). Thus (4) converges absolutely. A finite check of
the active-radius rules against exhaustive search for 200 directions is
in [parabolic_check.py](../sim/parabolic_check.py). The mixed comparisons
are the unresolved obstacle to a low-dimensional Airy formula.
