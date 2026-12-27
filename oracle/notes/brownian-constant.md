# The universal Brownian histogram constant

This supplements [the oracle limit](sharp-honest-oracle.md). All infima use
arbitrary **finite** partitions. There need not be a finite minimizer.

For a continuous path W on [0,T] let

    B(P) = sum h_i³/12,       Q(P) = sum (Δ_i W)²/h_i,
    V(P) = B(P)+Q(P).

Write A(T) for the expectation of the infimum for standard Brownian motion
and D(T) for the free version omitting the first and last Q charges (once
if there is only one piece). The constant C in the histogram theorem satisfies

    0.11946 < C < 0.3527.

The lower bound is in section 3 and the upper bound in
[parabolic-excursions.md](parabolic-excursions.md). Both use rational
arithmetic. The narrower interval in section 6 is probabilistic.

## 1. Existence, bounded boundary error and a scaling identity

Concatenation gives subadditivity of A. Cutting gives superadditivity of
D, since extra boundary pieces lose their Q charges and splitting decreases
B. Both are nonnegative and bounded above by 1+T³/12. Tiling with fixed
blocks and one remainder therefore gives limits inf A(T)/T and sup D(T)/T.

In fact **A(T)-D(T) is bounded uniformly in T**. For T≥4 take a measurable
free partition within 1 of its infimum (rational internal knots suffice).
Retain its knots in [1,T-1]. Repair each end up to the first retained knot
from that end. If there are no retained knots repair the entire path once.
A repaired length L≥1 contains an original piece of length at least
(L-2)_+, because there are no knots in the intervening interior. For
separate end repairs these credits come from disjoint pieces.

From the corresponding endpoint take floor(L)-1 unit steps and one last
step of length in [1,2). In coordinates from this end, the cost of the
step starting at integer j is bounded by

    U_j = 2/3 + sup_{0≤s≤2} |W(j+s)-W(j)|².

Use the time-reversed increment process at the right endpoint and extend
both beyond T if needed. Both have Brownian laws. The net repair cost is at most

    sum_{j=0}^{floor(L)-1} U_j - (L-2)_+³/12
    ≤ sum_{j≥0} (U_j-j)_+ + sup_{x≥1} [x²/2-(x-2)_+³/12].

The random series has finite expectation by the reflection principle
(or sum the identical marginal tail integrals using E U_0² < infinity).
This bound allows the repair length to depend on the entire path. All
remaining charges were already paid. Taking expectations proves the claim.
In particular for some finite K and all T,

    D(T)/T ≤ C = lim A(T)/T ≤ A(T)/T,     A(T)-D(T) ≤ K.

This controls the order of boundary effects. It does not imply that the
two finite-size biases cancel in their midpoint.

**Cost shares.** For any b>0 the limiting expected minimum per time of
bB+Q equals b^(1/3) C, by changing the time unit to b^(-1/3) and using
Brownian scaling. For any sequence of partitions with E V/T→C, testing
them in the b problem gives

    b^(1/3) C ≤ liminf [E V/T + (b-1) E B/T].

Taking b down to 1 from above and up to 1 from below squeezes E B/T
to C/3, hence E Q/T→2C/3. This applies to either boundary convention. It
also holds directly for the histogram oracle after multiplying its
approximation error by b in the local limit proof. The derivative a in
that proof becomes sqrt(b) a. The shares refer to expected costs, not to
the number of bins.

## 2. A constructive upper bound via Brownian bridge zeros

On [0,T] subtract the endpoint chord of W. In rescaled time on [0,1]
the residual divided by sqrt(T) is a standard bridge. Place knots only
at its zeros. Every chord then has the same slope W(T)/T, so Q is
W(T)²/T with expectation 1, no matter how many such knots we add.

Approach the full zero set with finite nested subsets dense in it. The
sum of cubed relative lengths decreases to the sum of cubed excursion
lengths. To see this, write the sum as the integral over three independent
uniform times of the indicator that all three lie in one piece. Almost
surely the zero set has zero Lebesgue measure by Fubini. Monotone limits
of these indicators give the claim. This is a pathwise competitor bound
on the infimum, so no measurable choice of the dense subsets is needed.

For 0<s<t<1 the probability that the bridge has no zero between s and t is

    p(s,t) = (2/π) asin sqrt(s(1-t)/(t(1-s))).

Indeed the bridge has the law (1-u)W(u/(1-u)); by reflection the
probability for Brownian motion between times a<b is
P(sqrt(a)|Z_1| > sqrt(b-a)|Z_2|) for independent standard normals,
giving the formula by rotational symmetry. Equivalently

    p(s,t) = integral_{0<g<s, t<d<1} dg dd /
             [2π sqrt(g(1-d)) (d-g)^(3/2)].

Differentiate in s and integrate in d to check the identity, using
p(0,t)=0. Integrating over the min and max of three uniforms, or
interchanging integrals, gives the expected sum of cubes as

    integral_{0<g<d<1} (d-g)^(3/2) / [2π sqrt(g(1-d))] dg dd
      = (1/2) integral_0^1 u^(3/2) du = 1/5.

Consequently A(T)/T ≤ 1/T + T²/60. Minimize at T³=30 to get the upper
bound. The improvement over deterministic equal spacing is a factor
5^(-1/3) in this bound alone.

## 3. A lower bound by tracking Brownian motion

**Computer-assisted.** For every $T>0$, $A(T)/T>0.11946$ with the same
strict margin for all $T$. AI agents derived and checked the argument.
No human has read it. The last step uses [rational arithmetic](../sim/brownian_lower.py).

Write $P$ for the polygon through the chosen points of $W$, including
the two endpoints. Its energy $\int P'^2$ is exactly $Q$. A curve of
small energy must stay far from Brownian motion in mean square. Yet
if $B$ is small, the knots force $P$ to follow the path closely.
The second assertion needs a bound simultaneous over all chords, since
the choice of knots can use the whole path.

**Cost of tracking.** For $\lambda>0$,
$$
\mathbb E\inf_P\left\{Q+\lambda^2\int_0^T(W-P)^2\right\}
\ge \lambda T/2 .
$$
Subtract the line joining the endpoints from both paths. Its energy
$W(T)^2/T$ adds to that of the residual polygon and has mean one.
In the orthonormal sine basis of $[0,T]$ the residual Brownian bridge
has mean square coefficient $1/\omega_k^2$ at $\omega_k=\pi k/T$,
$k\ge1$, since its covariance $\min(s,t)-st/T$ is the Dirichlet
Green kernel of $-d^2/dt^2$. For bridge coefficient $w$ and residual
polygon coefficient $p$, Parseval gives the contribution
$$
\omega_k^2p^2+\lambda^2(w-p)^2
\ge \frac{\lambda^2\omega_k^2}{\lambda^2+\omega_k^2}w^2 .
$$
Taking expectations after this pathwise bound gives at least
$1+\sum_{k\ge1}\lambda^2/(\lambda^2+\omega_k^2)$, which dominates
the integral of the same summand from $k=0$ to infinity.

**How far a chord can stray.** At a fixed interior time $t$ take any
two endpoints $t-l,t+r$ in the block, $l,r>0$. Put $d=lr/(l+r)$ and
let $e$ be chord height minus $W(t)$. For $b>0$ write
$H_b(t)=\sup_{l,r}(e^2-bd^2)_+$. Rational distances suffice by
continuity, giving joint measurability. For every $x>0$,
$$
\Pr(H_b(t)>x)\le 2(1+\sqrt{bx})e^{-\sqrt{bx}} .
$$
Indeed the increments from $t$ looking left and right are independent
Brownian motions. Extend each to the half-line and invert time
($X(s)\mapsto sX(1/s)$), which preserves Brownian law by covariance.
With $s=1/l$, $u=1/r$ the chord error is
$(X_1(s)+X_2(u))/(s+u)$ for these inverted motions.
Thus for some common sign and some $s,u>0$,
$$
\pm(X_1(s)+X_2(u))>\sqrt{b+x(s+u)^2}
\ge\sqrt{b/2}+\sqrt{x/2}(s+u).
$$
For either sign the two suprema of $\pm X_i(v)-\sqrt{x/2}\,v$
are independent exponentials of rate $\sqrt{2x}$ by the Brownian
hitting formula. Take the tail of their sum and add the two signs.
Integrating the trivial bound one up to $x=z^2/b$ and this tail
afterwards gives
$$
\mathbb E H_b(t)\le K/b,\qquad
K=z^2+4(z^2+3z+3)e^{-z}.
$$

**Using all tangent lines.** A tighter estimate replaces $K$ by
$K-4I(z)$, where $G$ denotes the survival function of a gamma variable
of shape $9/2$ and rate one, and
$$
 I(z)=420\int_0^{1/2}\!\!\int_0^w
 \frac{u^3(1-u)^3(w-u)}{w^2(1-w)^2}
 G\left(\frac{z\sqrt{w(1-w)}}{2u(1-u)}\right)\,du\,dw .
$$
Here is the derivation. After rescaling each inverted motion by
$X(t)\mapsto\sqrt x X(t/x)$ the positive-sign event requires
$X_1(s)+X_2(u)>\sqrt{bx+(s+u)^2}$ at some new times $s,u$.
For $0<v<1$ put
$$
 M(v)=\sum_{i=1}^2\sup_{t\ge0}(X_i(t)-vt),\qquad
 R(v)=\frac{M(v)}{\sqrt{1-v^2}},\qquad L=\inf_v R(v).
$$
Since $\sqrt{bx+(s+u)^2}\ge\sqrt{bx}\sqrt{1-v^2}+v(s+u)$ for
every $v$, the event implies $L\ge\sqrt{bx}$. Using the two signs
above $x=z^2/b$ gives
$b\mathbb E H_b(t)\le z^2+2\mathbb E(L^2-z^2)_+$.
At $v_0=1/\sqrt2$, $R(v_0)$ is a sum of two unit exponentials, so
replacing $L$ by $R(v_0)$ gives exactly $K$.

The sublevel sets of $R$ are intervals by convexity of $M$ and
concavity of $\sqrt{1-v^2}$. The function is locally Lipschitz and
diverges at either end almost surely, by Brownian unboundedness at
$v=0$ and positivity of the maximum at $v=1$. Thus for
$D=(R^2-z^2)_+$,
$$
 D(v_0)-\inf D=\int_0^{v_0}(D')_+\,dv+
 \int_{v_0}^1(-D')_+\,dv .
$$
Each integral has expectation $I(z)$.

To check this, write $m=M(v)$ and $\tau=-M'(v)$, the sum of the two
times of maximum. For fixed $v$ these maxima are unique almost surely
and attained in a compact time interval locally in $v$, since
$X_i(t)/t\to0$. The joint density is
$$
 \frac{4v^2 m^2}{\sqrt{2\pi\tau^3}}
 \exp\left(-\frac{(m+v\tau)^2}{2\tau}\right),\qquad m,\tau>0 .
$$
Indeed for one motion the maximum has rate $2v$. Given a maximum
of height $h$, its time has the first-passage law to $h$ with drift
$+v$. To see this, round the maximum down to a multiple $a$ of
$\varepsilon$. Given this rounded height, the first hit of $a$ has
the law conditional on reaching $a$, by the strong Markov property.
The first-passage density for drift $-v$ divided by $e^{-2va}$ is
the density for $+v$. As the mesh decreases to zero the hitting times
converge to the time of maximum, giving the assertion by continuity
of these laws in the height. The positive-drift hitting times add in
law by the strong Markov property. Multiplying by the density of the
sum of two exponentials gives the display.

Now $D'=2m(vm-(1-v^2)\tau)/(1-v^2)^2$ on $m>z\sqrt{1-v^2}$ and
zero below. Set $w=v^2$, $u=v\tau/(m+v\tau)$. The positive part
corresponds to $u<w$. In the density times the derivative and $dv$,
the integral over $m$ has factor
$m^{7/2}\exp(-vm/(2u(1-u)))$. Its lower cutoff gives the stated
gamma tail, and the remaining factor is
$420 u^3(1-u)^3(w-u)/(w^2(1-w)^2)$. This proves the first integral
formula. Reflecting $(w,u)$ to $(1-w,1-u)$ gives the second.

**Arithmetic.** The [certificate](../sim/brownian_lower.py) uses $z=3/2$.
It divides both axes into steps of $1/1024$, keeping only whole cells
inside $0<u<w<1/2$. It uses the left endpoint for $u(1-u)$, the
right endpoint for $w(1-w)$, and integrates $w-u$ exactly on each cell
using its value at the center. It rounds
the argument of $G$ up to multiples of $1/128$, discarding values
above 12. Gamma recursion and one integration by parts give
$$
 G(x)\ge e^{-x}\sqrt{x/\pi}
 \left(2+\frac{4x}3+\frac{8x^2}{15}+\frac{16x^3}{105}
 +\frac1{x+1/2}\right).
$$
Indeed $\int_x^\infty e^{-s}s^{-1/2}\,ds\ge
e^{-x}x^{-1/2}/(1+1/(2x))$. For the gamma tail use the degree 55 Taylor
minorant for the exponential clipped at zero. For $K$ bound $e^z$
below by its degree 13 Taylor sum. This gives $I(z)>0.3216$ and $K-4I(z)<9.6657$.

**Putting the bounds together.** On a piece of length $h$,
$\int_0^h [l(h-l)/h]^2\,dl=h^3/30$, so $\int d^2=2B/5$.
With $b=5/(2\lambda^2)$ every partition satisfies
$$
Q+\lambda^2\int_0^T(W-P)^2\le Q+B+\lambda^2\int_0^T H_b(t)\,dt .
$$
Take infima and expectations. This yields
$$
 A(T)/T\ge\lambda/2-(2/5)(K-4I(z))\lambda^4.
$$
Taking $\lambda=159/500$ gives the claimed bound. Already the single
tangent with $z=5/3$ and $\lambda=153/500$ gives $C>0.1147$.

## 4. How to approximate the continuum without a guessed error exponent

Consider finitely many optional sites (time, height), with fixed endpoints
and strictly increasing times. Minimize V over subsequences containing
the endpoints. The following estimates apply also to free costs.
Write h,k for adjacent selected lengths, p,q for their slopes with a
free slope set to zero. **At a minimum**

    |p-q| ≤ (h+k)/2.

Otherwise merging reduces the cost. The increase in B is hk(h+k)/4
and the saving in Q is hk(p-q)²/(h+k) or more if a free end is involved.

Move all interior site heights at speed at most ε. On an active partition
the absolute rate of change of V is bounded by
2ε sum |p-q| ≤ 2ε T. This applies to the minimum since there are finitely
many smooth competitors. Thus the minimum per time changes by at most
2ε under such a displacement over one unit of parameter time.

Next move interior times by at most η, preserving order, interpolating
linearly. At an active knot the time derivative has magnitude

    |(h²-k²)/4 - (p²-q²)| ≤ h|p|+k|q|+|h²-k²|/2.

Indeed express p+q as 2(hp+kq)/(h+k)+(k-h)(p-q)/(h+k) and use the
slope bound. The sum of the derivative magnitudes is at most

    2 sqrt(TQ) + sqrt(12 TB) ≤ 4 sqrt(TV).

Thus sqrt(min V/T) changes by at most 2η. The estimate extends by
limits to collapsing times inside groups, away from the endpoints:
along a fixed selected subsequence, unequal heights at coincident times
give infinite cost, equal heights can be combined with zero loss.
There are finitely many subsequences, and all collapsed internal pieces
are charged. The same proof works when several options share a time and
only one can be used.

**Range scheme.** Divide the time axis into cells of length h. At each
midpoint offer all heights between the minimum and maximum of the path
over its cell. Keep the two true endpoints. Denote the minimum per time
by R, and the true optimum per time by U. Then

    |sqrt(U)-sqrt(R)| ≤ h.

To prove it, take increasing finite site sets dense in every open cell,
including endpoints 0,T separately. Collapse their internal times to
cell midpoints. Before collapse, the optima tend to the full infimum by
continuity. Afterwards, the available heights become dense in each
cell range by continuity and the intermediate value theorem. The time
displacement is h/2. Finally replace each range by a finite net including
both extremes, with successive distances at most d. For its cost G,

    R ≤ G ≤ R+d.

For the second inequality include the finitely many optimizing heights
for R among the options, then move them to nearest net levels by at most
d/2. The height estimate applies. In particular the continuum cost is
between (sqrt((G-d)_+)-h)_+² and (sqrt(G)+h)², deterministically.
These bounds apply to any continuous path, regardless of roughness.
They are conservative for the tested grids.

An alternative deterministic approximation proof uses ordinary point
grids. Move heights in dense finite sets within each cell to the path
value at its midpoint, then collapse times. This costs at most twice
the maximum cell oscillation in cost per time and h in root cost.
The expected maximum oscillation tends to zero for fixed T by Brownian
continuity and integrable domination. Explicit tail bounds follow by
reflection and a union bound. Thus finite Gaussian integration suffices
in principle, without assuming any convergence law from the experiments.

## 5. Numerical experiment and its uncertainty

The [range optimizer](../sim/brownian_range.cpp) uses independent Brownian
increments and conditional bridge extrema. For unit duration, condition
on displacement x≥0 by reflecting if necessary. The upper maximum m
satisfies P(max>m|x)=exp(-2m(m-x)), m≥x. To simulate the lower extreme
given m use the absorbing heat kernel on (l,m) divided by the unrestricted
kernel. With D=m-l this is

    sum_{k integer} exp(-2 kD(kD+x)) - exp(-2(kD-l)(kD-l+x)).

This follows by reflecting the Gaussian kernel in each barrier (the image
sum has zero boundary values and the correct initial mass). Its m
derivative divided by 2(2m-x) exp(-2m(m-x)) gives P(min>l|max=m,x).
The implementation truncates the image sum and uses bisection. It uses
floating point and pseudo-random draws, not interval-certified sampling.

On N independent paths put S=sqrt(mean U), using either pinned or free
costs. As a functional of all Brownian motions, S is 1/sqrt(NT)-Lipschitz
under Cameron-Martin shifts. For fixed partitions this is the reverse
triangle inequality for the combined Euclidean vector of square-root
approximation costs and standardized increments, with shift norm bounded
by the integrated squared derivatives via Cauchy-Schwarz. Taking infima
preserves the bound. Equivalently first prove this on finite nested grids
of Gaussian increments and pass to the limit by one-piece domination.

Gaussian concentration gives either one-sided tail about E S at radius
s=sqrt(2 log(40)/(NT)) probability at most 1/40. Gaussian Poincare gives
Var(S)≤1/(NT). Applying a union bound to the needed two tails, using the
range inequalities and the triangle inequality in RMS, gives this 95%
interval under ideal sampling (bars mean averages over paths):

    [ (sqrt((Gbar_free-d)_+)-h-s)_+²,
      (sqrt(Gbar_pinned)+h+s)² + 1/(NT) ].

Indeed D(T)/T=E S_free² ≥ (E S_free)², and A(T)/T=E S_pinned²
≤ (E S_pinned)²+1/(NT). No correction extrapolating T is required.

On 768 fresh paths with T=128, h=1/128, d=0.01 the two average grid
costs are 0.215080 and 0.224996. The resulting interval rounds outward
to [0.1904, 0.2410]. It includes discretization and horizon effects
under the stated probabilistic assumptions. The midpoint 0.22004 is
a descriptive estimate, with no unbiasedness claim. Neither a closed
form nor three-decimal precision follows.

### Reproduction from the oracle project root

    g++ -Ofast -march=native -fopenmp -static sim/brownian_range.cpp -o range.exe
    ./range.exe 0
    ./range.exe 128 > sim/brownian_range.csv
    ./range.exe 768 long > sim/brownian_long.csv
    Rscript sim/brownian_bounds.R
    python sim/brownian_lower.py

The sampler check uses 200,000 draws. Observed mean minimum, maximum,
squared range and probability of staying within [-1,1] were -0.79884,
0.79782, 2.77642, 0.37092, respectively. Reference values are
-sqrt(2/π), sqrt(2/π), 4 log 2, and about 0.37078. The short experiment
uses separate seeds and compares grids on identical paths.

## 6. Longer independent run

The [1024 paired costs](../sim/brownian_precision.csv) give means of
0.218573 (free) and 0.219910 (pinned). Their midpoint is 0.219242
with Monte Carlo SE 0.000497. The mean gap is 0.001337 (SE 0.000044).
The conservative 95% interval for C under ideal sampling is
**[0.2075, 0.2262]**, rounded outwards. The midpoint is descriptive.
Its standard error measures sampling variation alone. See the
[full summary](../sim/brownian_precision_summary.csv). The 12-worker run
took 1186.4 seconds on a local Intel Core i7-12700.

This experiment fixes N = 1024 paths of duration T = 1024, time step
1/256 and maximum height spacing 0.005. Each path uses both boundary
conventions. The Monte Carlo standard error of the midpoint is the
sample standard deviation of the paired midpoints divided by 32.
[The analysis](../sim/brownian_precision.R) applies the same conservative
interval as in Section 5. It checks completeness and sorts by path ID.

The [parallel solver](../sim/brownian_precision.cpp) reuses the Brownian
range sampler. It discards a predecessor time when the minimum previous
cost plus the cubic charge and squared distance between the two height
ranges divided by elapsed time already exceeds a feasible cost for
every destination height, for both boundary conventions. The greatest
distance between the two ranges' endpoints gives such an upper bound
when used with the cheapest predecessor. A block can also be skipped
using just its minimum previous cost and the smallest cubic charge.
The first and last free edges receive their cubic charges only.

From the oracle project root with Rtools45 and R on PATH, run in PowerShell

    g++ -Ofast -march=native -fopenmp -static sim/brownian_precision.cpp -o ../.lake/bm_prec.exe
    ../.lake/bm_prec.exe 1 1024 1024 256 .005 12 9400000 > sim/brownian_precision.csv
    Rscript sim/brownian_precision.R

Arguments are the first path ID, path count, duration, reciprocal time
step, maximum height spacing, worker count and seed offset. The seed is
the offset plus the path ID. Workers can run disjoint ranges on different
machines. Keep one CSV header when combining them and use the same
compiler and standard library for identical pseudo-random draws.
The numerical check against the original optimizer used 36 paths at
the earlier resolution and eight at the new resolution, with offset
721000. The costs agreed to the 12 significant digits saved for each.

## 7. A multilevel estimate

Write $C=\varphi(2)-\sum_{k\ge1}(\varphi(2^k)-\varphi(2^{k+1}))$, where $\varphi(r)$ is the least cost per unit length with knots in $\frac1r\mathbb Z$. Each difference is estimated on common paths, so its variance is small, and coarse meshes are cheap. The boundary term at the start is removed by a difference of two costs on the same path. In about two minutes on four cores ([multilevel.cpp](../sim/placement/multilevel.cpp)) this gives $\varphi(4096)=0.2225$ with standard error $0.0001$, summed over all levels.

The rest $\varphi(4096)-C$ is extrapolated from $cr^{-1/2}+c'r^{-e}$, fitted to $r\ge64$. It gives $C=0.2200$ for $e=\frac34$ and $0.2194$ for $e=1$, with statistical errors $0.0001$. The value $e=\frac32$ does not fit ($\chi^2=55$ with 5 degrees of freedom). So $C\approx0.2197\pm0.0005$, where the error is the choice of $e$ and is a judgment. This agrees with section 6, which uses other code and another method. The exponent $\frac12$ is assumed.

*Exact shares.* Replace $L^3/12$ by $aL^3/12$. By scaling the least cost is $a^{1/3}C$. The derivative at $a=1$ shows that in the optimum the bias is exactly one third of the cost and the noise two thirds.

*Before and after the data.* With deterministic knots of the best variable spacing the limit of the scaled risk is $\frac32 6^{-1/3}\int(f|f'|)^{2/3}$, with $\frac32 6^{-1/3}=0.8255$ (classical, not in Lean). The oracle that sees the sample has $C\int(f|f'|)^{2/3}$. So the ratio of the risks does not depend on $f$. It is $C/0.8255\approx0.266$. As the risks are of order $n^{-2/3}$, the oracle does as well as deterministic knots with $(0.8255/C)^{3/2}\approx7.3$ times the sample. The conservative 95% interval of section 6 for $C$ gives $[0.251,0.274]$ for the ratio and $[6.97,7.94]$ for the factor. Equal bins are worse by the factor $(\int f'^2)^{1/3}/\int(f|f'|)^{2/3}\ge1$, by Hölder's inequality. For the normal density this gives 8.6 in place of 7.3.
