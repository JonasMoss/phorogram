# Parabolic excursions and the honest histogram constant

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

## 4. One extra split per bridge excursion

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

A simpler rigorous certificate uses Jensen twice. Since E area=sqrt(π/8)
(by the one-time Maxwell law), Ψ(s)≥exp(-s sqrt(π/8)). Average over v
with density 8 sqrt(v(1-v))/π. The mean of v^(3/2)+(1-v)^(3/2) is
256/(105π). Thus the v integral including the two transforms is at least

    (π/8) exp(-μ w),       μ = 256/(105 sqrt(8π)).

At T=18/5, [rational arithmetic](../sim/parabolic_upper.py) bounds (3)
above by **0.4295**. It uses π>3.14159265 and the odd degree 31 Taylor
minorant for exp(-y), integrating each monomial exactly. For the lower
bound see [section 3 of the Brownian note](brownian-constant.md#3-a-lower-bound-by-tracking-brownian-motion).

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
